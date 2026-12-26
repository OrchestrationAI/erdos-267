module
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Data.Nat.Squarefree

/- Independent appendix to Proof of Erdős 267
   Irrationality for bounded dyadic counts and Erdős 267 (ratio gaps).
   Both ReturnBound and IsolationBound are proved in this file.
   No proof of the Erdős problem from a different project is imported. -/
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Analysis.SpecificLimits.Fibonacci
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section



open Real Filter
open scoped Topology goldenRatio
namespace Fib267

noncomputable def ratio (n : ℕ) : ℝ := (Nat.fib (n+1) : ℝ) / (Nat.fib n : ℝ)
noncomputable def term (b j : ℕ) : ℝ := 1 / (Nat.fib (b*2^j) : ℝ)

theorem cassini (n : ℕ) :
    (Nat.fib (n+1) : ℝ)^2 - (Nat.fib n : ℝ) * Nat.fib (n+1)
      - (Nat.fib n : ℝ)^2 = (-1 : ℝ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.fib_add_two, Nat.cast_add, pow_succ (-1 : ℝ) n, ← ih]
    ring

theorem telescope (n : ℕ) (hn : 0 < n) (he : Even n) :
    ratio n - ratio (2*n) = 1 / (Nat.fib (2*n) : ℝ) := by
  have hf : (0 : ℝ) < Nat.fib n := by exact_mod_cast Nat.fib_pos.mpr hn
  have hd : (0 : ℝ) < Nat.fib (2*n) := by
    exact_mod_cast Nat.fib_pos.mpr (show 0 < 2*n by omega)
  have hc := cassini n
  rw [he.neg_one_pow] at hc
  have hm : (Nat.fib (2*n) : ℝ) =
      (Nat.fib n : ℝ) * (2 * Nat.fib (n+1) - (Nat.fib n : ℝ)) := by
    rw [Nat.fib_two_mul, Nat.cast_mul, Nat.cast_sub (by
      have : Nat.fib n ≤ Nat.fib (n+1) := Nat.fib_le_fib_succ
      omega), Nat.cast_mul, Nat.cast_ofNat]
  unfold ratio
  field_simp
  rw [hm, Nat.fib_two_mul_add_one, Nat.cast_add, Nat.cast_pow, Nat.cast_pow]
  linarith only [congrArg (fun z : ℝ => (Nat.fib n : ℝ) * z) hc]

theorem chainSum (b : ℕ) (hb : 0 < b) :
    HasSum (term b) ((ratio (b*2) - φ) + ∑ i ∈ Finset.range 2, term b i) := by
  apply (hasSum_nat_add_iff (f := term b) 2).mp
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun i => by unfold term; positivity) _).mpr
  let N := fun i : ℕ => b*2^(i+1)
  have hn : StrictMono N := by
    apply strictMono_nat_of_lt_succ
    intro i
    change b*2^(i+1) < b*2^(i+1+1)
    rw [pow_succ 2 (i+1), ← mul_assoc]
    have hp : 0 < b*2^(i+1) := by positivity
    omega
  have ht : Tendsto (fun i => ratio (N i)) atTop (𝓝 φ) :=
    tendsto_fib_succ_div_fib_atTop.comp hn.tendsto_atTop
  have hs (n : ℕ) : ∑ i ∈ Finset.range n, term b (i+2) =
      ratio (b*2) - ratio (N n) := by
    induction n with
    | zero => simp [N]
    | succ n ih =>
      have hn' : 0 < N n := by unfold N; positivity
      have ev : Even (N n) := by
        unfold N
        rw [pow_succ, ← mul_assoc, mul_two]
        exact ⟨_, rfl⟩
      have step : N (n+1) = 2*N n := by unfold N; rw [pow_succ 2 (n+1)]; ring
      have ts : term b (n+2) = ratio (N n) - ratio (N (n+1)) := by
        change 1 / (Nat.fib (N (n+1)) : ℝ) = _
        rw [step, telescope _ hn' ev]
      rw [Finset.sum_range_succ, ih, ts]
      ring
  simp_rw [hs]
  exact ht.const_sub _

theorem chainForm (b : ℕ) (hb : 0 < b) :
    ∃ q : ℚ, (∑' j, term b j) = (q : ℝ) - φ := by
  rw [(chainSum b hb).tsum_eq, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add]
  let q : ℚ := (Nat.fib (b*2+1) : ℚ) / Nat.fib (b*2) +
    (1 : ℚ) / Nat.fib (b*2^0) + (1 : ℚ) / Nat.fib (b*2^1)
  refine ⟨q, ?_⟩
  unfold q ratio term
  push_cast
  ring

theorem irrational_chain (b : ℕ) (hb : 0 < b) :
    Irrational (∑' j, (1 : ℝ) / Nat.fib (b*2^j)) := by
  obtain ⟨q, hq⟩ := chainForm b hb
  change Irrational (∑' j, term b j)
  rw [hq]
  exact goldenRatio_irrational.ratCast_sub q

theorem irrational_chains (s : Finset ℕ) (ne : s.Nonempty)
    (pos : ∀ b ∈ s, 0 < b) (r : ℚ) :
    Irrational ((r : ℝ) + ∑ b ∈ s, ∑' j, term b j) := by
  choose! q hq using fun b hb => chainForm b (pos b hb)
  have e : (r : ℝ) + ∑ b ∈ s, ∑' j, term b j =
      ((r + ∑ b ∈ s, q b : ℚ) : ℝ) - (s.card : ℝ)*φ := by
    rw [Finset.sum_congr (s₁ := s) (s₂ := s) rfl hq, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul]
    push_cast
    ring
  rw [e]
  exact (goldenRatio_irrational.natCast_mul (Finset.card_pos.mpr ne).ne').ratCast_sub _

end Fib267


open Real
open scoped goldenRatio
namespace Fib267

-- Section 2. A lattice point with small product must be the origin.
theorem normGap (a b : ℤ)
    (small : |((a : ℝ) + b * φ) * (a + b * ψ)| < 1) : a = 0 ∧ b = 0 := by
  have hn : ((a : ℝ) + b * φ) * (a + b * ψ) =
      ((a*a+a*b-b*b : ℤ) : ℝ) := by
    push_cast
    calc
      _ = (a : ℝ)*a + a*b*(φ+ψ) + b*b*(φ*ψ) := by ring
      _ = _ := by rw [goldenRatio_add_goldenConj, goldenRatio_mul_goldenConj]; ring
  have hi : |a*a+a*b-b*b| < (1 : ℤ) := by
    rw [hn] at small
    exact_mod_cast small
  have hz : a*a+a*b-b*b = 0 := by rw [abs_lt] at hi; omega
  rw [hz, Int.cast_zero] at hn
  have hb : b = 0 := by
    by_contra h
    have ne : (b : ℝ) ≠ 0 := by exact_mod_cast h
    rcases mul_eq_zero.mp hn with e | e
    · apply goldenRatio_irrational.ne_rational (-a) b
      rw [eq_div_iff ne, Int.cast_neg, mul_comm]
      linarith
    · apply goldenConj_irrational.ne_rational (-a) b
      rw [eq_div_iff ne, Int.cast_neg, mul_comm]
      linarith
  subst b
  simp_all

end Fib267

/- Lattice -/
open Real
open scoped goldenRatio
namespace Fib267.Appendix
noncomputable section
def Pair (x y : ℝ) : Prop :=
  ∃ a b : ℤ, x = a + b * φ ∧ y = a + b * ψ

theorem Pair.int (k : ℤ) : Pair k k := ⟨k,0, by simp, by simp⟩

theorem Pair.add {a b c d : ℝ} (p : Pair a b) (q : Pair c d) : Pair (a+c) (b+d) := by
  obtain ⟨m,n,rfl,rfl⟩ := p
  obtain ⟨u,v,rfl,rfl⟩ := q
  exact ⟨m+u,n+v, by push_cast; ring, by push_cast; ring⟩

theorem Pair.sub {a b c d : ℝ} (p : Pair a b) (q : Pair c d) : Pair (a-c) (b-d) := by
  obtain ⟨m,n,rfl,rfl⟩ := p
  obtain ⟨u,v,rfl,rfl⟩ := q
  exact ⟨m-u,n-v, by push_cast; ring, by push_cast; ring⟩

theorem Pair.mul {a b c d : ℝ} (p : Pair a b) (q : Pair c d) : Pair (a*c) (b*d) := by
  obtain ⟨m,n,rfl,rfl⟩ := p
  obtain ⟨u,v,rfl,rfl⟩ := q
  refine ⟨m*u+n*v,m*v+n*u+n*v, ?_, ?_⟩
  · push_cast
    linarith only [congrArg (fun z : ℝ => (n : ℝ)*v*z) goldenRatio_sq]
  · push_cast
    linarith only [congrArg (fun z : ℝ => (n : ℝ)*v*z) goldenConj_sq]

theorem Pair.pow {x y : ℝ} (p : Pair x y) (n : ℕ) : Pair (x^n) (y^n) := by
  induction n with
  | zero => simpa using Pair.int 1
  | succ n h => rw [pow_succ, pow_succ]; exact h.mul p

theorem Pair.sum {ι : Type} (s : Finset ι) (a b : ι → ℝ)
    (h : ∀ i ∈ s, Pair (a i) (b i)) : Pair (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Pair.int 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem Pair.small {x y : ℝ} (p : Pair x y) (h : |x*y| < 1) : x = 0 ∧ y = 0 := by
  obtain ⟨m,n,rfl,rfl⟩ := p
  obtain ⟨rfl,rfl⟩ := Fib267.normGap m n h
  simp

theorem units : Pair φ ψ := ⟨0,1,by simp,by simp⟩
theorem inverseUnits : Pair φ⁻¹ ψ⁻¹ := by
  refine ⟨-1,1,?_,?_⟩
  · rw [inv_goldenRatio]; push_cast; linarith [goldenRatio_add_goldenConj]
  · rw [inv_goldenConj]; push_cast; linarith [goldenRatio_add_goldenConj]

theorem radical : Pair (√5) (-√5) := by
  refine ⟨-1,2,?_,?_⟩ <;> simp only [goldenRatio, goldenConj] <;> push_cast <;> ring

-- The finite prefix of the hit expansion evaluated at the two embeddings.
def pref (c : ℕ → ℤ) (N : ℕ) (z : ℝ) : ℝ :=
  ∑ h ∈ Finset.range (N+1), (c h : ℝ)*z^(N-h)

theorem prefixPair (c : ℕ → ℤ) (N : ℕ) :
    Pair (pref c N φ) (pref c N ψ) :=
  Pair.sum _ _ _ fun _ _ => (Pair.int _).mul (units.pow _)

-- b_N and its conjugate, followed by the exact-return implication.
def residual (u w z r : ℝ) (c : ℕ → ℤ) (N : ℕ) := u*z^N - w*r*pref c N z

theorem exactReturn {u u' : ℝ} (hu : Pair u u') (w : ℤ) (c : ℕ → ℤ) (N : ℕ)
    (h : |residual u w φ (√5) c N - u| *
        |residual u' w ψ (-√5) c N - u'| < 1) :
    residual u w φ (√5) c N = u ∧ residual u' w ψ (-√5) c N = u' := by
  have r := (hu.mul (units.pow N)).sub (((Pair.int w).mul radical).mul (prefixPair c N))
  rw [← abs_mul] at h
  exact ⟨sub_eq_zero.mp ((r.sub hu).small h).1, sub_eq_zero.mp ((r.sub hu).small h).2⟩

-- Concrete smallness threshold, with both constants absorbed into A.
theorem returnEstimate (x y A K : ℝ) (k : 0 < K) (a : 0 ≤ A)
    (size : A^2 < K^3) (hx : |x| ≤ A / K^6) (hy : |y| ≤ A*K^3) :
    |x| * |y| < 1 := by
  apply lt_of_le_of_lt (mul_le_mul hx hy (abs_nonneg _) (by positivity))
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  calc
    _ = A^2*K^3 := by ring
    _ < K^3*K^3 := mul_lt_mul_of_pos_right size (by positivity)
    _ = _ := by ring

-- Subtraction of frozen contributions after conjugate return.
theorem recoverPast (u' w r m past frozen tail y : ℝ)
    (hw : 0 < w) (hr : 0 < r)
    (he : u'*y + w*r*(past + (1-y)*frozen) = u')
    (hm : u' = w*r*(m+tail+frozen)) :
    past = (1-y)*(m+tail) := by
  apply mul_left_cancel₀ (mul_pos hw hr).ne'
  rw [hm] at he
  linarith only [he]

end
end Fib267.Appendix

/- Counting -/
open Real
namespace Fib267.Appendix
noncomputable section

def Dyadic (A : Set ℕ) (D : ℕ) : Prop :=
  ∀ s : ℕ, 0 < s → ∀ F : Finset ℕ,
    (∀ n ∈ F, n ∈ A ∧ s ≤ n ∧ n < 2*s) → F.card ≤ D

theorem gapDyadic (n : ℕ → ℕ) (mono : StrictMono n)
    (r : ℝ) (hr : 1 < r) (gap : ∀ i, r * n i ≤ (n (i+1) : ℝ)) :
    ∃ D, 0 < D ∧ Dyadic (Set.range n) D := by
  obtain ⟨D,hD⟩ := pow_unbounded_of_one_lt 2 hr
  have dp : 0 < D := Nat.pos_of_ne_zero (by intro e; simp [e] at hD)
  have grow (i k : ℕ) : r^k * n i ≤ (n (i+k) : ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ r)).trans (gap (i+k))
  refine ⟨D,dp,?_⟩
  intro s hs F h
  by_cases empty : F.Nonempty
  · choose! j hj using fun a ha => (h a ha).1
    obtain ⟨m,hm,low⟩ := F.exists_min_image j empty
    have high (a : ℕ) (ha : a ∈ F) : j a < j m + D := by
      by_contra! ge
      have g : 2 * (n (j m) : ℝ) ≤ n (j a) :=
        (mul_le_mul_of_nonneg_right hD.le (by positivity)).trans
          ((grow _ _).trans (by exact_mod_cast mono.monotone ge))
      rw [hj m hm, hj a ha] at g
      have gg : 2*m ≤ a := by exact_mod_cast g
      have := (h m hm).2.1
      have := (h a ha).2.2
      omega
    apply le_trans (b := (Finset.range D).card) _ (Finset.card_range D).le
    apply Finset.card_le_card_of_injOn (fun a => j a - j m)
    · intro a ha
      exact Finset.mem_range.mpr (by change j a - j m < D; have := high a ha; omega)
    · intro a ha b hb eq
      change j a - j m = j b - j m at eq
      have l := low a ha
      have k := low b hb
      have e : j a = j b := by omega
      exact (hj a ha).symm.trans ((congrArg n e).trans (hj b hb))
  · simp [Finset.not_nonempty_iff_eq_empty.mp empty]

theorem dyadicFinite {A : Set ℕ} {D : ℕ} (hd : Dyadic A D) (k s : ℕ)
    (hs : 0 < s) (F : Finset ℕ) (hf : ∀ n ∈ F, n ∈ A ∧ s ≤ n ∧ n < 2^k*s) :
    F.card ≤ D*k ∧ ∑ n ∈ F, (1 : ℝ)/n ≤ 2*D/s := by
  induction k generalizing F s with
  | zero =>
    have e : F = ∅ := Finset.eq_empty_of_forall_notMem fun n hn => by
      have := hf n hn
      simp at this
      omega
    simp [e]; positivity
  | succ k ih =>
    let L := F.filter (fun n => n < 2*s)
    let U := F.filter (fun n => ¬ n < 2*s)
    have lo := hd s hs L (by
      intro n hn
      obtain ⟨f,b⟩ := Finset.mem_filter.mp hn
      exact ⟨(hf n f).1,(hf n f).2.1,b⟩)
    obtain ⟨cu,su⟩ := ih (2*s) (by omega) U (by
      intro n hn
      obtain ⟨f,b⟩ := Finset.mem_filter.mp hn
      exact ⟨(hf n f).1,le_of_not_gt b,by rw [← mul_assoc,← pow_succ]; exact (hf n f).2.2⟩)
    constructor
    · have eq : L.card + U.card = F.card := Finset.card_filter_add_card_filter_not (fun n => n < 2*s)
      rw [Nat.mul_succ]; omega
    · have ps : 0 < (s : ℝ) := by exact_mod_cast hs
      have sl : ∑ n ∈ L, (1 : ℝ)/n ≤ D*(1/(s:ℝ)) := by
        have v := Finset.sum_le_card_nsmul L (fun n => (1:ℝ)/n) (1/(s:ℝ)) (by
          intro n hn
          apply one_div_le_one_div_of_le ps
          exact_mod_cast (hf n (Finset.mem_filter.mp hn).1).2.1)
        rw [nsmul_eq_mul] at v
        exact v.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast lo) (by positivity))
      rw [← Finset.sum_filter_add_sum_filter_not F (fun n => n < 2*s)]
      apply (add_le_add sl su).trans
      push_cast
      apply le_of_eq
      ring

-- At most one solution per quotient by n / gcd(n,Q).
theorem congruenceCount (Q n L : ℕ) (hn : 0 < n) (F : Finset ℕ)
    (bound : ∀ k ∈ F, k ≤ L)
    (same : ∀ i ∈ F, ∀ j ∈ F, Q*i ≡ Q*j [MOD n]) :
    F.card ≤ L / (n / Nat.gcd n Q) + 1 := by
  let r := n / Nat.gcd n Q
  apply le_trans (b := (Finset.range (L/r+1)).card) _ (Finset.card_range _).le
  apply Finset.card_le_card_of_injOn (fun k => k/r)
  · intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (bound i hi)))
  · intro i hi j hj h
    have e : i % r = j % r := (same i hi j hj).cancel_left_div_gcd hn
    change i / r = j / r at h
    rw [← Nat.mod_add_div i r, ← Nat.mod_add_div j r, h, e]

theorem countPlus (Q n d L : ℕ) (hn : 0 < n) (F : Finset ℕ)
    (bound : ∀ k ∈ F, k ≤ L) (hits : ∀ k ∈ F, n ∣ Q*k+d) :
    F.card ≤ L / (n / Nat.gcd n Q) + 1 := by
  apply congruenceCount _ _ _ hn _ bound
  intro i hi j hj
  exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl d)
    ((Nat.modEq_zero_iff_dvd.mpr (hits i hi)).trans (Nat.modEq_zero_iff_dvd.mpr (hits j hj)).symm)

theorem countMinus (Q n d L : ℕ) (hn : 0 < n) (F : Finset ℕ)
    (bound : ∀ k ∈ F, k ≤ L) (hits : ∀ k ∈ F, d ≤ Q*k ∧ n ∣ Q*k-d) :
    F.card ≤ L / (n / Nat.gcd n Q) + 1 := by
  have eq (i) (hi : i ∈ F) : Q*i ≡ d [MOD n] := by
    have h := (Nat.modEq_zero_iff_dvd.mpr (hits i hi).2).add_right d
    rwa [Nat.sub_add_cancel (hits i hi).1,zero_add] at h
  exact congruenceCount Q n L hn F bound fun i hi j hj => (eq i hi).trans (eq j hj).symm
end
end Fib267.Appendix

/- Window -/
open Real
open scoped goldenRatio
namespace Fib267.Appendix
noncomputable section

def x : ℝ := φ⁻¹
theorem xpos : 0 < x := inv_pos.mpr goldenRatio_pos
theorem xlt : x < 1 := inv_lt_one_of_one_lt₀ one_lt_goldenRatio

-- A finite list of hits. The index type distinguishes hits at the same distance.
def block {ι : Type} (s : Finset ι) (d : ι → ℕ) (e : ι → ℤ) (z : ℝ) : ℝ :=
  ∑ i ∈ s, (e i : ℝ)*z^(d i)

theorem blockBound {ι : Type} (s : Finset ι) (d : ι → ℕ) (e : ι → ℤ)
    (z B : ℝ) (signs : ∀ i ∈ s, |(e i : ℝ)| ≤ 1)
    (powers : ∀ i ∈ s, |z|^(d i) ≤ B) :
    |block s d e z| ≤ s.card * B := by
  unfold block
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul, abs_pow]
  exact le_trans (mul_le_of_le_one_left (by positivity) (signs i hi)) (powers i hi)

theorem early {ι : Type} (s : Finset ι) (d : ι → ℕ) (e : ι → ℤ)
    (t C : ℕ) (signs : ∀ i ∈ s, |(e i : ℝ)| ≤ 1)
    (dist : ∀ i ∈ s, d i + C ≤ t)
    (size : 100*(s.card : ℝ) < φ^C)
    (close : |block s d e x| ≤ 5*x^t) : block s d e x = 0 := by
  have pp : Pair (block s d e x) (block s d e ψ⁻¹) :=
    Pair.sum _ _ _ fun _ _ => (Pair.int _).mul (inverseUnits.pow _)
  have hp := goldenRatio_pos
  have hp' := xpos
  have b := blockBound s d e ψ⁻¹ (φ^t/φ^C) signs (by
    intro i hi
    rw [inv_goldenConj, abs_neg, abs_of_pos hp, le_div_iff₀ (by positivity), ← pow_add]
    exact pow_le_pow_right₀ one_lt_goldenRatio.le (dist i hi))
  apply (Pair.small pp ?_).1
  rw [abs_mul]
  apply lt_of_le_of_lt (mul_le_mul close b (abs_nonneg _) (by positivity))
  unfold x
  rw [inv_pow]
  have pos : 0 < φ^C := by positivity
  calc
    _ = 5*(s.card : ℝ)/φ^C := by field_simp
    _ < 1 := by rw [div_lt_iff₀ pos]; linarith [Nat.cast_nonneg (α := ℝ) s.card]

theorem late {ι : Type} (s : Finset ι) (d : ι → ℕ) (e : ι → ℤ)
    (t C : ℕ) (signs : ∀ i ∈ s, |(e i : ℝ)| ≤ 1)
    (dist : ∀ i ∈ s, t+C ≤ d i)
    (size : 100*(s.card : ℝ) < φ^C)
    (y : ℝ) (tail : |y| ≤ x^t/100) :
    |block s d e x + y| < x^t/50 := by
  have xp := xpos
  have hp := goldenRatio_pos
  have b := blockBound s d e x (x^(t+C)) signs (by
    intro i hi
    rw [abs_of_pos xp]
    exact pow_le_pow_of_le_one xp.le xlt.le (dist i hi))
  have r : (s.card : ℝ)*x^(t+C) < x^t/100 := by
    rw [pow_add, show x^C = 1/φ^C by rw [x, inv_pow, one_div]]
    field_simp
    linarith
  linarith [abs_add_le (block s d e x) y]

-- Both first-difference cases give the same separated interval.
def FirstCase (s t : ℕ) (v η : ℝ) : Prop :=
  (s = t ∧ η = 0 ∧ x^s/4 < v ∧ |v| ≤ 4*x^s) ∨
  (s = 2*t ∧ η = -1 ∧ |v| ≤ 4*x^s)

theorem separated {s t : ℕ} {v η : ℝ} (h : FirstCase s t v η)
    (big : x^t < 1/8) :
    x^t/4 ≤ |v-η*x^t| ∧ |v-η*x^t| ≤ 4*x^t := by
  have hp := pow_pos xpos t
  rcases h with ⟨rfl,rfl,lo,hi⟩ | ⟨rfl,rfl,hi⟩
  · rw [zero_mul,sub_zero]
    exact ⟨lo.le.trans (le_abs_self _),hi⟩
  · rw [pow_mul',pow_two] at hi
    rw [abs_le] at hi
    have z := mul_lt_mul_of_pos_left big hp
    constructor
    · apply le_trans _ (le_abs_self _)
      linarith
    · rw [abs_le]; constructor <;> linarith

-- A center with the bounds in the last paragraph of the appendix.
structure Window (s t C : ℕ) (v η : ℝ) where
  left : Finset ℕ
  right : Finset ℕ
  dist : ℕ → ℕ
  sign : ℕ → ℤ
  y : ℝ
  lsign : ∀ i ∈ left, |(sign i : ℝ)| ≤ 1
  rsign : ∀ i ∈ right, |(sign i : ℝ)| ≤ 1
  ldist : ∀ i ∈ left, dist i + C ≤ t
  rdist : ∀ i ∈ right, t + C ≤ dist i
  lsize : 100*(left.card : ℝ) < φ^C
  rsize : 100*(right.card : ℝ) < φ^C
  tail : |y| ≤ x^t/100
  initial : FirstCase s t v η
  big : x^t < 1/8

def Window.shifted {s t C v η} (w : Window s t C v η) :=
  block w.left w.dist w.sign x + η*x^t + (block w.right w.dist w.sign x + w.y)

theorem noReturn {s t C v η} (w : Window s t C v η) : w.shifted ≠ v := by
  intro eq
  unfold Window.shifted at eq
  have h := late _ _ _ t C w.rsign w.rdist w.rsize _ w.tail
  obtain ⟨lo,hi⟩ := separated w.initial w.big
  rw [abs_lt] at h
  rw [abs_le] at hi
  have pp := pow_pos xpos t
  have z := early _ _ _ t C w.lsign w.ldist w.lsize (by
    rw [abs_le]; constructor <;> linarith)
  have small : |v-η*x^t| < x^t/4 := by
    rw [abs_lt]; constructor <;> linarith
  exact (not_lt_of_ge lo) small
end
end Fib267.Appendix

/- Hits -/
open Real
open scoped goldenRatio
namespace Fib267.Appendix
noncomputable section

def hitTerm (n j : ℕ) : ℝ := (-1 : ℝ)^(n*j)*x^((2*j+1)*n)

theorem binetHits (n : ℕ) (hn : 0 < n) :
    HasSum (hitTerm n) (1 / (√5 * (Nat.fib n : ℝ))) := by
  have hp := goldenRatio_pos
  have xx := xpos
  have eq : ψ / φ = -x^2 := by
    rw [div_eq_mul_inv, show ψ = -x by rw [x, inv_goldenRatio, neg_neg]]
    unfold x
    ring
  have hsmall : |(ψ/φ)^n| < 1 := by
    rw [abs_pow, eq, abs_neg, abs_of_pos (by positivity)]
    exact pow_lt_one₀ (by positivity) (pow_lt_one₀ xx.le xlt (by decide)) hn.ne'
  have h (j : ℕ) : hitTerm n j = x^n * ((ψ/φ)^n)^j := by
    rw [hitTerm, eq, ← pow_mul, neg_eq_neg_one_mul (x^2), mul_pow, ← pow_mul,
      show (2*j+1)*n = n+2*(n*j) by ring, pow_add]
    ring
  rw [funext h, coe_fib_eq, mul_div_cancel₀ _ (show √5 ≠ 0 by positivity)]
  convert (hasSum_geometric_of_abs_lt_one hsmall).mul_left (x^n) using 1
  rw [x, inv_pow, ← mul_inv, div_pow ψ φ n, mul_sub, mul_one, mul_div_cancel₀ _ (pow_ne_zero n goldenRatio_ne_zero), one_div]

-- Shifting by a frozen period skips exactly m terms of this single progression.
theorem frozen (n m N : ℕ) (hn : 0 < n) (period : N = 2*n*m) (four : 4 ∣ N) :
    HasSum (fun j => φ^N * hitTerm n (j+m)) (1 / (√5 * (Nat.fib n : ℝ))) := by
  have even : Even (n*m) := by
    obtain ⟨l,hl⟩ := four
    rw [period, mul_assoc] at hl
    exact ⟨l, by omega⟩
  have h (j : ℕ) : φ^N * hitTerm n (j+m) = hitTerm n j := by
    rw [hitTerm,hitTerm,mul_add n j m,pow_add,even.neg_one_pow,mul_one,
      show (2*(j+m)+1)*n = N+(2*j+1)*n by rw [period]; ring, pow_add]
    unfold x
    rw [inv_pow]
    have := goldenRatio_pos
    field_simp
  rw [funext h]
  exact binetHits n hn

def OddHit (n H : ℕ) := ∃ j : ℕ, H = (2*j+1)*n

theorem centralPositive (n H j : ℕ) (four : 4 ∣ H) (eq : H = (2*j+1)*n) :
    Even n ∧ (-1 : ℝ)^(n*j) = 1 := by
  have even : Even n := by
    obtain ⟨a,ha⟩ := four
    rw [eq,add_mul,one_mul,mul_assoc] at ha
    exact even_iff_two_dvd.mpr (by omega)
  exact ⟨even, (even.mul_right j).neg_one_pow⟩

theorem uniqueOdd (i j a b : ℕ) (ha : Odd a) (hb : Odd b)
    (e : 2^i*a = 2^j*b) : i = j := by
  have no (i j a b : ℕ) (ha : Odd a) (e : 2^i*a = 2^j*b) (lt : i < j) : False := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ j from lt)
    rw [pow_add, pow_succ, mul_assoc, mul_assoc] at e
    have hh := Nat.eq_of_mul_eq_mul_left (show 0 < 2^i by positivity) e
    obtain ⟨q,hq⟩ := ha
    omega
  exact le_antisymm (le_of_not_gt (no j i b a hb e.symm)) (le_of_not_gt (no i j a b ha e))

-- The odd hits of the doubling chain partition the positive multiples.
theorem chainPartition (u H : ℕ) (hu : 0 < u) (hH : 0 < H) (div : u ∣ H) :
    ∃! j : ℕ, OddHit (u*2^j) H := by
  obtain ⟨m,rfl⟩ := div
  obtain ⟨i,a,ha,eq⟩ := Nat.exists_eq_two_pow_mul_odd (show m ≠ 0 by
    intro e; simp [e] at hH)
  refine ⟨i, ?_, ?_⟩
  · obtain ⟨r,hr⟩ := ha
    exact ⟨r,by rw [eq,hr]; ring⟩
  · rintro j ⟨r,hr⟩
    apply uniqueOdd j i (2*r+1) a ⟨r,rfl⟩ ha
    apply Nat.eq_of_mul_eq_mul_left hu
    rw [← eq,hr]
    ring

-- Half-index branch. The forced hit is at distance t and has negative
-- signed coefficient after the missing term is subtracted.
theorem halfIndex (t q k : ℕ) (ht : 0 < t) (res : k*q % 4 = 1) :
    OddHit (2*t) (t*q*k+t) ∧ ¬ (4*t ∣ t*q*k+t) := by
  let j := k*q / 4
  have h : k*q = 4*j+1 := by unfold j; omega
  have eq : t*q*k+t = (2*j+1)*(2*t) := by
    rw [show t*q*k = t*(k*q) by ring, h]
    ring
  refine ⟨⟨j,eq⟩,?_⟩
  rw [eq,show 4*t = (2*t)*2 by ring, mul_comm (2*j+1), Nat.mul_dvd_mul_iff_left (by omega)]
  omega

end
end Fib267.Appendix

/- Offsets -/
namespace Fib267.Appendix

theorem offsetUnique (t C z a b : ℕ) (lar : 2*C < z)
    (ha : t ≤ a+C ∧ a ≤ t+C) (hb : t ≤ b+C ∧ b ≤ t+C)
    (da : z ∣ a) (db : z ∣ b) : a = b := by
  rcases lt_trichotomy a b with l | e | g
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt l) (Nat.dvd_sub db da)
    omega
  · exact e
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt g) (Nat.dvd_sub da db)
    omega

-- z is the full p-part of Q. At most one candidate in the interval
-- is divisible by z. One of k = 0 or k = 1 modulo p protects the interval.
theorem localChoice (Q t C p z : ℕ) (lar : 2*C < z) (dz : z ∣ Q)
    (maximal : ¬ z*p ∣ Q) :
    ∃ a : ℕ, a ≤ 1 ∧ ∀ k, k ≡ a [MOD p] → ∀ d, t ≤ d+C → d ≤ t+C →
      ¬ z*p ∣ Q*k+d := by
  have transport (k a d : ℕ) (h : k ≡ a [MOD p]) :
      z*p ∣ Q*k+d ↔ z*p ∣ Q*a+d := by
    obtain ⟨j,ej⟩ := dz
    have m := ((h.mul_left j).mul_left' z).add_right d
    rw [← mul_assoc, ← mul_assoc z j a, ← ej] at m
    exact m.dvd_iff (dvd_refl _)
  by_cases ex : ∃ a, t ≤ a+C ∧ a ≤ t+C ∧ z*p ∣ a
  · obtain ⟨a,h1,h2,h3⟩ := ex
    refine ⟨1,le_rfl,?_⟩
    intro k hk d hd he bad
    have e := (transport k 1 d hk).mp bad
    rw [mul_one] at e
    have zd := (Nat.dvd_add_iff_right dz).mpr (dvd_trans (dvd_mul_right z p) e)
    have eq := offsetUnique t C z d a lar ⟨hd,he⟩ ⟨h1,h2⟩ zd
      (dvd_trans (dvd_mul_right z p) h3)
    rw [eq] at e
    exact maximal ((Nat.dvd_add_iff_left h3).mpr e)
  · refine ⟨0, by decide, ?_⟩
    intro k hk d hd he bad
    have e := (transport k 0 d hk).mp bad
    rw [mul_zero,zero_add] at e
    exact ex ⟨d,hd,he,e⟩

theorem simultaneousChoice (Q t C : ℕ) (S : Finset ℕ) (Z : ℕ → ℕ)
    (nz : ∀ p ∈ S, p ≠ 0) (cop : Set.Pairwise (S : Set ℕ) Nat.Coprime)
    (lar : ∀ p ∈ S, 2*C < Z p) (dz : ∀ p ∈ S, Z p ∣ Q)
    (maximal : ∀ p ∈ S, ¬ Z p*p ∣ Q) :
    ∃ a : ℕ, ∀ k, k ≡ a [MOD ∏ p ∈ S, p] → ∀ p ∈ S,
      ∀ d, t ≤ d+C → d ≤ t+C → ¬ Z p*p ∣ Q*k+d := by
  choose! r _ hr using fun p hp => localChoice Q t C p (Z p) (lar p hp) (dz p hp) (maximal p hp)
  obtain ⟨a,ha⟩ := Nat.chineseRemainderOfFinset r id S nz cop
  refine ⟨a, ?_⟩
  intro k hk p hp
  have m : p ∣ ∏ j ∈ S, j := Finset.dvd_prod_of_mem (fun j => j) hp
  exact hr p hp k ((hk.of_dvd m).trans (ha p hp))

-- Other indices cannot contribute when the reduced modulus is two
-- and the hit occurs at the half-index offset.
theorem onlyForced (n t g : ℕ) (ht : 0 < t) (hg : g ∣ t)
    (eq : n = g*2) (mn : 2*t ≤ n) : n = 2*t := by
  have := Nat.le_of_dvd ht hg
  omega

theorem offsetCount (g R : ℕ) (hg : 0 < g) (F : Finset ℕ)
    (h : ∀ d ∈ F, 0 < d ∧ d ≤ R ∧ g ∣ d) : F.card ≤ R/g := by
  have e : (Finset.Icc 1 (R/g)).card = R/g := by simp [Nat.card_Icc]
  apply le_trans _ e.le
  apply Finset.card_le_card_of_injOn (fun i => i/g)
  · intro i hi
    obtain ⟨a,b,c⟩ := h i hi
    exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd a c) hg, Nat.div_le_div_right b⟩
  · intro i hi j hj eq
    have := congrArg (fun m => m * g) (show i/g = j/g from eq)
    simpa only [Nat.div_mul_cancel (h i hi).2.2, Nat.div_mul_cancel (h j hj).2.2] using this

-- Sum over distances through R for a fixed n. Multiplying by n
-- clears the denominator. This includes the endpoint error.
theorem pairsAtIndex (n g L R : ℕ) (hg : 0 < g) (dvd : g ∣ n)
    (ds : Finset ℕ) (ok : ∀ d ∈ ds, 0 < d ∧ d ≤ R ∧ g ∣ d)
    (hits : ℕ → ℕ) (bound : ∀ d ∈ ds, hits d ≤ L/(n/g)+1) :
    (∑ d ∈ ds, hits d)*n ≤ L*R + R*n := by
  have a := Finset.sum_le_card_nsmul ds hits _ bound
  rw [smul_eq_mul] at a
  have b := offsetCount g R hg ds ok
  have h1 : ds.card*g ≤ R := (Nat.le_div_iff_mul_le hg).mp b
  have h2 : (L/(n/g))*n ≤ L*g := by
    calc
      _ = L/(n/g)*(n/g)*g := by rw [mul_assoc, Nat.div_mul_cancel dvd]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  have h3 : ds.card ≤ R := b.trans (Nat.div_le_self _ _)
  apply (Nat.mul_le_mul_right n a).trans
  rw [mul_add,mul_one,add_mul]
  apply Nat.add_le_add _ (Nat.mul_le_mul_right _ h3)
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left _ h2).trans (by
    rw [mul_left_comm]; exact Nat.mul_le_mul_left _ h1)
end Fib267.Appendix

/- Aggregate -/
open Real
namespace Fib267.Appendix
noncomputable section

-- The finite counting bound before division by the residue class size.
theorem finiteCount {A : Set ℕ} {D : ℕ} (hd : Dyadic A D) (s k L R Q : ℕ)
    (hs : 0 < s) (F : Finset ℕ)
    (hf : ∀ n ∈ F, n ∈ A ∧ s ≤ n ∧ n < 2^k*s)
    (ds : ℕ → Finset ℕ) (hits : ℕ → ℕ → ℕ)
    (ok : ∀ n ∈ F, ∀ d ∈ ds n, 0 < d ∧ d ≤ R ∧ Nat.gcd n Q ∣ d)
    (bound : ∀ n ∈ F, ∀ d ∈ ds n, hits n d ≤ L/(n / Nat.gcd n Q)+1) :
    (∑ n ∈ F, ∑ d ∈ ds n, (hits n d : ℝ)) ≤
      L*(R:ℝ)*(2*D/s) + R*(D:ℝ)*k := by
  obtain ⟨card,mass⟩ := dyadicFinite hd k s hs F hf
  have h (n : ℕ) (hn : n ∈ F) :
      (∑ d ∈ ds n, (hits n d : ℝ)) ≤ L*(R:ℝ)*(1/n)+R := by
    have pn := hs.trans_le (hf n hn).2.1
    have p : (0 : ℝ) < n := by exact_mod_cast pn
    have c := pairsAtIndex n (Nat.gcd n Q) L R (Nat.gcd_pos_of_pos_left Q pn)
      (Nat.gcd_dvd_left _ _) _ (ok n hn) _ (bound n hn)
    apply le_of_mul_le_mul_right _ p
    rw [add_mul, mul_assoc, one_div, inv_mul_cancel₀ p.ne', mul_one]
    exact_mod_cast c
  apply (Finset.sum_le_sum h).trans
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  apply add_le_add (mul_le_mul_of_nonneg_left mass (by positivity))
  rw [mul_comm (F.card:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast card) (by positivity)

-- Weighted geometric tail via the exact identity 1 - x = x².
theorem geoIdentity : 1-x = x^2 := by
  unfold x
  rw [inv_goldenRatio,neg_sq,goldenConj_sq]
  ring

theorem tailStep (R : ℕ) :
    ((R:ℝ)+1)*x^(R+1) + (((R:ℝ)+2)*x^(R+2)/(1-x) + x^(R+3)/(1-x)^2) =
      ((R:ℝ)+1)*x^(R+1)/(1-x) + x^(R+2)/(1-x)^2 := by
  have h : 0 < 1-x := sub_pos.mpr xlt
  rw [show x^(R+3) = x^(R+1)*x^2 by rw [← pow_add],
      show x^(R+2) = x^(R+1)*x by rw [← pow_succ]]
  field_simp
  ring

def tailCost (R : ℕ) : ℝ := ((R:ℝ)+1)*x^(R+1)/(1-x) + x^(R+2)/(1-x)^2

theorem tailCostBound (R : ℕ) (hr : 3 ≤ R) : tailCost R ≤ ((R:ℝ)+1)*x^(R-3) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hr
  unfold tailCost
  rw [geoIdentity, Nat.add_sub_cancel_left,
    show 3+m+1=m+4 by omega, show 3+m+2=m+5 by omega, pow_add x m 4, pow_add x m 5]
  have xp := xpos
  push_cast
  have hx : x^2 + x = 1 := by linarith [geoIdentity]
  have he : ((3:ℝ)+m+1)*(x^m*x^4)/x^2 + x^m*x^5/(x^2)^2 =
      x^m*((3+m+1)*x^2 + x) := by field_simp
  rw [he,mul_comm _ (x^m)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← geoIdentity]
  nlinarith [show 0 ≤ (m : ℝ)*x by positivity]

theorem tailFinite (R l : ℕ) :
    ∑ i ∈ Finset.range l, ((R:ℝ)+i+1)*x^(R+i+1) ≤ tailCost R := by
  have eq (m : ℕ) :
      (∑ i ∈ Finset.range m, ((R:ℝ)+i+1)*x^(R+i+1)) + tailCost (R+m) = tailCost R := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, add_assoc, ← ih]
      congr 1
      have e := tailStep (R+m)
      unfold tailCost
      push_cast at *
      convert e using 2; ring
  have xp := xpos
  have hx : 0 < 1-x := sub_pos.mpr xlt
  exact le_of_le_of_eq (le_add_of_nonneg_right (by unfold tailCost; positivity)) (eq l)

end
end Fib267.Appendix

/- Bridge -/
open Real
open scoped goldenRatio
namespace Fib267.Appendix
noncomputable section

-- For positive strictly increasing n, no index i > H contributes at H.
def coeff (n : ℕ → ℕ) (H : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (H+1), ∑ j ∈ Finset.range (H+1),
    if (2*j+1)*n i = H then (-1 : ℤ)^(n i*j) else 0

def total (n : ℕ → ℕ) : ℝ := ∑' i, (1 : ℝ) / Nat.fib (n i)
def futureDiff (n : ℕ → ℕ) (N : ℕ) : ℝ :=
  total n * φ^N - √5*pref (coeff n) N φ - total n
def pastDiff (n : ℕ → ℕ) (y : ℝ) (N : ℕ) : ℝ :=
  y * ψ^N + √5*pref (coeff n) N ψ - y

-- The second real parameter represents the field conjugate of the total.
theorem discrepancyPair (n : ℕ → ℕ) (N : ℕ) (w : ℤ) (y : ℝ)
    (p : Pair (w*total n) (w*y)) :
    Pair (w * futureDiff n N) (w * pastDiff n y N) := by
  have a := ((p.mul (units.pow N)).sub
    (((Pair.int w).mul radical).mul (prefixPair (coeff n) N))).sub p
  unfold futureDiff pastDiff
  convert a using 1 <;> ring

theorem zeroDiscrepancy (n : ℕ → ℕ) (N : ℕ) (w : ℤ) (hw : w ≠ 0) (y : ℝ)
    (p : Pair (w*total n) (w*y))
    (h : |futureDiff n N| * |pastDiff n y N| < 1 / (w : ℝ)^2) :
    futureDiff n N = 0 ∧ pastDiff n y N = 0 := by
  have nz : (w : ℝ) ≠ 0 := by exact_mod_cast hw
  have r := discrepancyPair n N w y p
  have small : |(w * futureDiff n N)*(w * pastDiff n y N)| < 1 := by
    rw [show (w * futureDiff n N)*(w * pastDiff n y N) =
      futureDiff n N * pastDiff n y N * (w : ℝ)^2 by ring, abs_mul, abs_mul,
      abs_of_nonneg (sq_nonneg (w : ℝ))]
    exact (lt_div_iff₀ (sq_pos_of_ne_zero nz)).mp h
  exact ⟨(mul_eq_zero.mp (r.small small).1).resolve_left nz,
    (mul_eq_zero.mp (r.small small).2).resolve_left nz⟩

def GoodPeriod (n : ℕ → ℕ) (K Q : ℕ) : Prop :=
  0 < K ∧ K ≤ Q ∧ 4 ∣ Q ∧ Q ≤ 2^(3*K^2) ∧ ∀ i, n i ≤ K → 2*n i ∣ Q

-- A class is parameterized by k = a + M*(j+1). Indices j run from 0 to L-1.
def center (Q M a j : ℕ) := Q * (a + M*(j+1))

-- The uniform product estimate. Uniformly in the period,
-- more than 3/4 of a sufficiently long class have small product.
def ProductEstimate (n : ℕ → ℕ) (y : ℝ) : Prop :=
  ∀ M : ℕ, 0 < M → ∀ ε : ℝ, 0 < ε → ∃ K₀ : ℕ,
  ∀ K ≥ K₀, ∀ Q, GoodPeriod n K Q → ∀ a : ℕ, a < M →
  ∃ L₀ : ℕ, ∀ L ≥ L₀, ∃ F : Finset ℕ, F ⊆ Finset.range L ∧
    3*L < 4*F.card ∧ ∀ j ∈ F,
      |futureDiff n (center Q M a j)| * |pastDiff n y (center Q M a j)| < ε

-- In the rational specialization y = total n, a positive hit with
-- error < 1/2 obstructs return. Otherwise use the two signed windows.
def Isolated (n : ℕ → ℕ) (y : ℝ) (N : ℕ) : Prop :=
  (∃ z : ℕ, 1 ≤ z ∧ |pastDiff n y N / √5 - z| < 1/2) ∨
  (∃ s t C v η, ∃ W : Window s t C v η,
    futureDiff n N = √5 * (W.shifted - v))

def WindowEstimate (n : ℕ → ℕ) (y : ℝ) : Prop :=
  ∃ M : ℕ, 0 < M ∧ ∀ K₀ : ℕ, ∃ K ≥ K₀, ∃ Q, GoodPeriod n K Q ∧
    ∃ a : ℕ, a < M ∧ ∀ L₀ : ℕ, ∃ L ≥ L₀, ∃ G : Finset ℕ, G ⊆ Finset.range L ∧
      L ≤ 4*G.card ∧ ∀ j ∈ G, Isolated n y (center Q M a j)

theorem meet (L : ℕ) (F G : Finset ℕ) (hf : F ⊆ Finset.range L)
    (hg : G ⊆ Finset.range L) (f : 3*L < 4*F.card) (g : L ≤ 4*G.card) :
    ∃ i ∈ F, i ∈ G := by
  have a := Finset.card_le_card (Finset.union_subset hf hg)
  rw [Finset.card_range] at a
  have b := Finset.card_union_add_card_inter F G
  have c : 0 < (F ∩ G).card := by omega
  obtain ⟨i,hi⟩ := Finset.card_pos.mp c
  exact ⟨i,Finset.mem_inter.mp hi⟩

theorem incompatible (n : ℕ → ℕ) (y : ℝ) (w : ℤ) (hw : w ≠ 0)
    (p : Pair (w*total n) (w*y)) (small : ProductEstimate n y)
    (iso : WindowEstimate n y) : False := by
  obtain ⟨M,hm,avail⟩ := iso
  have nz : (w : ℝ) ≠ 0 := by exact_mod_cast hw
  obtain ⟨K₀,good⟩ := small M hm (1 / (w : ℝ)^2) (by positivity)
  obtain ⟨K,hK,Q,hQ,a,ha,windows⟩ := avail K₀
  obtain ⟨L₀,large⟩ := good K hK Q hQ a ha
  obtain ⟨L,hL,G,hg,g,gi⟩ := windows L₀
  obtain ⟨F,hf,f,fi⟩ := large L hL
  obtain ⟨i,hi,hj⟩ := meet L F G hf hg f g
  obtain ⟨ft,pt⟩ := zeroDiscrepancy n _ w hw y p (fi i hi)
  rcases gi i hj with ⟨z,hz,e⟩ | ⟨s,t,C,v,η,W,e⟩
  · rw [pt,zero_div,zero_sub,abs_neg,abs_of_nonneg (Nat.cast_nonneg z)] at e
    have : (1 : ℝ) ≤ z := by exact_mod_cast hz
    linarith
  · rw [e] at ft
    exact noReturn W (sub_eq_zero.mp ((mul_eq_zero.mp ft).resolve_left (by positivity)))

def EventuallyDoubling (A : Set ℕ) : Prop :=
  ∃ B : Finset ℕ, (∀ b ∈ B, Odd b) ∧ ∃ N : ℕ,
    ∀ m ≥ N, m ∈ A ↔ ∃ b ∈ B, ∃ j : ℕ, m = b*2^j

theorem classificationOfEstimates (n : ℕ → ℕ) (y : ℝ) (w : ℤ) (hw : w ≠ 0)
    (p : Pair (w*total n) (w*y)) (small : ProductEstimate n y)
    (windows : ¬ EventuallyDoubling (Set.range n) → WindowEstimate n y) :
    EventuallyDoubling (Set.range n) := by
  by_contra h
  exact incompatible n y w hw p small (windows h)

-- The two uniform estimates, specialized to rationality.
-- Neither is asserted as an axiom. They are explicit theorem arguments.
def ReturnBound : Prop :=
  ∀ n : ℕ → ℕ, (∀ i, 0 < n i) → StrictMono n →
    ∀ D, Dyadic (Set.range n) D → ProductEstimate n (total n)
def IsolationBound : Prop :=
  ∀ n : ℕ → ℕ, (∀ i, 0 < n i) → StrictMono n →
    ∀ D, Dyadic (Set.range n) D → WindowEstimate n (total n)

theorem dyadicOfEstimates (returnBound : ReturnBound) (isolation : IsolationBound)
    (n : ℕ → ℕ) (pos : ∀ i, 0 < n i) (mono : StrictMono n)
    (D : ℕ) (hd : Dyadic (Set.range n) D) : Irrational (total n) := by
  rintro ⟨q,hq⟩
  have nz : (q.den : ℤ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have eq : ((q.den : ℤ) : ℝ) * total n = q.num := by
    rw [← hq, Rat.cast_def, Int.cast_natCast]
    have pn : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    field_simp
  have p : Pair ((q.den : ℤ) * total n) ((q.den : ℤ) * total n) := by
    rw [eq]; exact Pair.int _
  exact incompatible n _ _ nz p (returnBound n pos mono D hd) (isolation n pos mono D hd)

theorem ratioGapOfEstimates (returnBound : ReturnBound) (isolation : IsolationBound)
    (n : ℕ → ℕ) (pos : ∀ i, 0 < n i) (mono : StrictMono n)
    (r : ℝ) (hr : 1 < r) (gap : ∀ i, r ≤ (n (i+1) : ℝ) / n i) :
    Irrational (∑' i, (1 : ℝ) / Nat.fib (n i)) := by
  obtain ⟨D,_,hd⟩ := gapDyadic n mono r hr (fun i => (le_div_iff₀
    (by exact_mod_cast pos i : (0 : ℝ) < n i)).mp (gap i))
  exact dyadicOfEstimates returnBound isolation n pos mono D hd

end
end Fib267.Appendix

/- Converse -/
open Real
open scoped goldenRatio
namespace Fib267.Appendix
noncomputable section

def chain (b : ℕ) := Set.range (fun j : ℕ => b*2^j)
def masked (A : Set ℕ) (m : ℕ) : ℚ := A.indicator (fun k => (1 : ℚ) / Nat.fib k) m

theorem maskSum (n : ℕ → ℕ) (inj : Function.Injective n) (z : ℝ) :
    HasSum (fun j => (1 : ℝ) / Nat.fib (n j)) z ↔
    HasSum (fun m => (masked (Set.range n) m : ℝ)) z := by
  rw [← inj.hasSum_iff (f := fun m => (masked (Set.range n) m : ℝ)) (by
    intro i hi; simp [masked,Set.indicator_of_notMem hi])]
  have e : (fun j => (1 : ℝ) / Nat.fib (n j)) =
      (fun m => (masked (Set.range n) m : ℝ)) ∘ n := by
    funext j
    simp [masked]
  rw [e]

theorem oddBase (b c m : ℕ) (hb : Odd b) (hc : Odd c)
    (h : m ∈ chain b) (g : m ∈ chain c) : b = c := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := g
  change b * 2^i = m at hi
  change c * 2^j = m at hj
  have e : 2^i*b = 2^j*c := by rw [mul_comm, hi, mul_comm, hj]
  have k := uniqueOdd _ _ _ _ hb hc e
  subst j
  exact Nat.eq_of_mul_eq_mul_left (by positivity) e

theorem eventualSum (n : ℕ → ℕ) (mono : StrictMono n)
    (shape : EventuallyDoubling (Set.range n)) :
    ∃ B : Finset ℕ, B.Nonempty ∧ (∀ b ∈ B, 0 < b) ∧
      ∃ r : ℚ, HasSum (fun i => (1:ℝ) / Nat.fib (n i))
        ((r:ℝ) + ∑ b ∈ B, ∑' j, term b j) := by
  obtain ⟨B,odd,N,hN⟩ := shape
  have pos (b) (hb : b ∈ B) : 0 < b := by obtain ⟨k,e⟩ := odd b hb; omega
  have ne : B.Nonempty := by
    obtain ⟨b,hb,_⟩ := (hN (n N) (mono.id_le N)).mp (Set.mem_range_self N)
    exact ⟨b,hb⟩
  let correction := fun m => masked (Set.range n) m - ∑ b ∈ B, masked (chain b) m
  have vanish (m : ℕ) (hm : m ∉ Finset.range N) : correction m = 0 := by
    have h := hN m (by simpa using hm)
    apply sub_eq_zero.mpr
    by_cases mem : m ∈ Set.range n
    · obtain ⟨b,hb,j,ej⟩ := h.mp mem
      have hmb : m ∈ chain b := ⟨j,ej.symm⟩
      rw [Finset.sum_eq_single_of_mem b hb]
      · simp only [masked,Set.indicator_of_mem mem,Set.indicator_of_mem hmb]
      · intro c hc diff
        have no : m ∉ chain c := fun t => diff (oddBase c b m (odd c hc) (odd b hb) t hmb)
        exact Set.indicator_of_notMem no _
    · rw [Finset.sum_eq_zero]
      · exact Set.indicator_of_notMem mem _
      · intro b hb
        have no : m ∉ chain b := by
          rintro ⟨j,ej⟩
          exact mem (h.mpr ⟨b,hb,j,ej.symm⟩)
        exact Set.indicator_of_notMem no _
  refine ⟨B,ne,pos,∑ m ∈ Finset.range N, correction m,?_⟩
  have cc : HasSum (fun m => (correction m : ℝ))
      ((∑ m ∈ Finset.range N, correction m : ℚ) : ℝ) := by
    push_cast
    exact hasSum_sum_of_ne_finset_zero (fun i hi => by simp [vanish i hi])
  have per (b) (hb : b ∈ B) : HasSum (fun m => (masked (chain b) m : ℝ))
      (∑' j, term b j) := by
    have inj : Function.Injective (fun j : ℕ => b*2^j) := by
      intro i j eq
      exact (pow_right_strictMono₀ (show 1 < (2:ℕ) by decide)).injective
        (Nat.eq_of_mul_eq_mul_left (pos b hb) eq)
    exact (maskSum _ inj _).mp (chainSum b (pos b hb)).summable.hasSum
  apply (maskSum n mono.injective _).mpr
  have both := cc.add (hasSum_sum per)
  simpa only [correction, Rat.cast_sub, Rat.cast_sum,sub_add_cancel] using both

theorem eventualIrrational (n : ℕ → ℕ) (mono : StrictMono n)
    (shape : EventuallyDoubling (Set.range n)) : Irrational (total n) := by
  obtain ⟨B,ne,pos,r,sum⟩ := eventualSum n mono shape
  rw [total,sum.tsum_eq]
  exact irrational_chains B ne pos r

theorem eventualValue (n : ℕ → ℕ) (mono : StrictMono n)
    (shape : EventuallyDoubling (Set.range n)) :
    ∃ q : ℚ, ∃ m : ℕ, 0 < m ∧ total n = (q : ℝ) - m*φ := by
  obtain ⟨B,ne,pos,r,sum⟩ := eventualSum n mono shape
  choose! q hq using fun b hb => chainForm b (pos b hb)
  refine ⟨r+∑ b ∈ B, q b,B.card, Finset.card_pos.mpr ne, ?_⟩
  rw [total, sum.tsum_eq, Finset.sum_congr (s₁ := B) (s₂ := B) rfl hq,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  push_cast
  ring

-- A common integer denominator for both embeddings of Q(phi).
def InField (a : ℝ) := ∃ w : ℤ, w ≠ 0 ∧ ∃ y : ℝ, Pair (w*a) (w*y)

theorem eventualInField (n : ℕ → ℕ) (mono : StrictMono n)
    (shape : EventuallyDoubling (Set.range n)) : InField (total n) := by
  obtain ⟨q,m,_,eq⟩ := eventualValue n mono shape
  have nz : (q.den : ℤ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  refine ⟨q.den,nz,(q:ℝ) - m*ψ,q.num,-((q.den:ℤ)*m),?_,?_⟩
  · rw [eq, Rat.cast_def]
    push_cast
    have hp : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    field_simp
    ring
  · rw [Rat.cast_def]
    push_cast
    have hp : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    field_simp
    ring

-- Full equivalence conditional on the two analytic inputs for field elements.
theorem fieldIffOfEstimates (n : ℕ → ℕ) (mono : StrictMono n)
    (small : ∀ y : ℝ, ProductEstimate n y)
    (iso : ¬ EventuallyDoubling (Set.range n) → ∀ y : ℝ, WindowEstimate n y) :
    InField (total n) ↔ EventuallyDoubling (Set.range n) := by
  refine ⟨?_,eventualInField n mono⟩
  rintro ⟨w,hw,y,p⟩
  exact classificationOfEstimates n y w hw p (small y) (fun h => iso h y)
end
end Fib267.Appendix


/- Atoms -/
open Real Filter
open scoped goldenRatio
namespace Fib267.Appendix
noncomputable section

def atom (a h : ℕ) : ℤ := ∑ j ∈ Finset.range (h+1),
    if (2*j+1)*a = h then (-1 : ℤ)^(a*j) else 0

lemma atom_hit {a : ℕ} (pa : 0 < a) (j : ℕ) :
    atom a ((2*j+1)*a) = (-1 : ℤ)^(a*j) := by
  have jlt := Nat.le_mul_of_pos_right (2*j+1) pa
  unfold atom
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega)), if_pos rfl]
  intro i _ ne
  exact if_neg (fun e => ne (by have := Nat.eq_of_mul_eq_mul_right pa e; omega))

lemma atom_miss {a h : ℕ} (miss : ¬ OddHit a h) : atom a h = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  exact if_neg (fun e => miss ⟨j,e.symm⟩)

lemma atom_info {a h : ℕ} (pa : 0 < a) (nz : atom a h ≠ 0) :
    a ≤ h ∧ a ∣ h ∧ |(atom a h : ℝ)| = 1 := by
  obtain ⟨j,rfl⟩ := of_not_not (fun m => nz (atom_miss m) : ¬¬ OddHit a h)
  rw [atom_hit pa]
  exact ⟨Nat.le_mul_of_pos_left _ (by omega), dvd_mul_left _ _, by simp⟩

lemma atom_shift {a N : ℕ} (pa : 0 < a) (per : 2*a ∣ N) (four : 4 ∣ N) (h : ℕ) :
    atom a (N+h) = atom a h := by
  obtain ⟨m,rfl⟩ := per
  have ev : Even (a*m) := by
    obtain ⟨l,hl⟩ := four
    rw [mul_assoc] at hl
    exact ⟨l,by omega⟩
  by_cases hit : OddHit a h
  · obtain ⟨j,rfl⟩ := hit
    rw [show 2*a*m+(2*j+1)*a = (2*(j+m)+1)*a by ring,
      atom_hit pa,atom_hit pa,mul_add,pow_add,ev.neg_one_pow,mul_one]
  rw [atom_miss hit]
  apply atom_miss
  rintro ⟨j,e⟩
  have le : m ≤ j := by
    by_contra! lt
    have cmp := Nat.mul_lt_mul_of_pos_right (show 2*j+1 < 2*m by omega) pa
    rw [show 2*a*m = 2*m*a by ring] at e
    omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  apply hit
  refine ⟨k,?_⟩
  rw [show (2*(m+k)+1)*a = 2*a*m + (2*k+1)*a by ring] at e
  omega

lemma coeff_expand {n : ℕ → ℕ} (pos : ∀ i, 0 < n i) (mono : StrictMono n)
    {h U : ℕ} (le : h ≤ U) :
    (coeff n h : ℝ) = ∑ i ∈ Finset.range (U+1), (atom (n i) h : ℝ) := by
  change ((∑ i ∈ Finset.range (h+1), atom (n i) h : ℤ) : ℝ) = _
  rw [Int.cast_sum]
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro i _ hi
  have out : h+1 ≤ i := by simpa using hi
  have ni : i ≤ n i := mono.id_le i
  have e : atom (n i) h = 0 := by
    by_contra ne
    have := (atom_info (pos i) ne).1
    omega
  simp [e]

lemma coeff_zero {n : ℕ → ℕ} (pos : ∀ i, 0 < n i) : coeff n 0 = 0 := by
  simp [coeff,(pos 0).ne']

lemma indexSeries {n : ℕ → ℕ} (pos : ∀ i, 0 < n i) (mono : StrictMono n) :
    HasSum (fun h => (coeff n h : ℝ)*x^h) (total n / √5) := by
  let f := fun h i : ℕ => (atom (n i) h : ℝ)*x^h
  have xp := xpos
  have col (i) : HasSum (fun h => f h i) (1 / (√5*(Nat.fib (n i) : ℝ))) := by
    let g := fun j : ℕ => (2*j+1)*n i
    have inj : Function.Injective g := by
      intro a b eq
      have := Nat.eq_of_mul_eq_mul_right (pos i) eq
      omega
    rw [← inj.hasSum_iff (f := fun h => f h i) (by
      intro h out
      have miss : ¬OddHit (n i) h := by rintro ⟨j,e⟩; exact out ⟨j,e.symm⟩
      simp [f,atom_miss miss])]
    have e : (fun h => f h i) ∘ g = hitTerm (n i) := by
      funext j
      simp only [Function.comp_apply,g,f,atom_hit (pos i),hitTerm]
      push_cast
      rfl
    rw [e]
    exact binetHits _ (pos i)
  have row (h) : HasSum (f h) ((coeff n h : ℝ)*x^h) := by
    rw [coeff_expand pos mono (le_refl h),Finset.sum_mul]
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    have out : h+1 ≤ i := by simpa using hi
    have ni : i ≤ n i := mono.id_le i
    have e : atom (n i) h = 0 := by
      by_contra ne
      have := (atom_info (pos i) ne).1
      omega
    simp [f,e]
  have sm : Summable (Function.uncurry f) := by
    apply Summable.of_norm_bounded (g := fun p : ℕ × ℕ => if p.2 ≤ p.1 then x^p.1 else 0)
    · rw [summable_prod_of_nonneg (by intro p; simp only [Pi.zero_apply]; split <;> positivity)]
      have ss (h : ℕ) : HasSum (fun i : ℕ => if i ≤ h then x^h else 0) (((h:ℝ)+1)*x^h) := by
        have hs := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) (s := Finset.range (h+1))
          (f := fun i : ℕ => if i ≤ h then x^h else 0) (by
            intro i hi; exact if_neg (by simp at hi; omega))
        have hh : ∑ i ∈ Finset.range (h+1), (if i ≤ h then x^h else 0) =
            ∑ _i ∈ Finset.range (h+1), x^h := by
          apply Finset.sum_congr rfl
          intro i hi
          exact if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
        rw [hh,Finset.sum_const,nsmul_eq_mul,Finset.card_range,Nat.cast_add,Nat.cast_one] at hs
        exact hs
      refine ⟨fun h => (ss h).summable,?_⟩
      simp_rw [fun h => (ss h).tsum_eq]
      have a := summable_pow_mul_geometric_of_norm_lt_one 1 (r := x)
        (by rw [Real.norm_eq_abs,abs_of_pos xp]; exact xlt)
      simpa only [pow_one,add_mul,one_mul] using a.add (summable_geometric_of_lt_one xp.le xlt)
    · rintro ⟨h,i⟩
      simp only [Function.uncurry,f,Real.norm_eq_abs,abs_mul]
      by_cases zero : atom (n i) h = 0
      · simp only [zero,Int.cast_zero,abs_zero,zero_mul]; split <;> positivity
      obtain ⟨le,_,e⟩ := atom_info (pos i) zero
      have ni : i ≤ n i := mono.id_le i
      rw [if_pos (ni.trans le), e, one_mul, abs_of_pos (by positivity)]
  have eq : (fun h => (coeff n h:ℝ)*x^h) = fun h => ∑' i, f h i :=
    funext (fun h => (row h).tsum_eq.symm)
  rw [eq]
  apply sm.prod.hasSum_iff.mpr
  change (∑' h, ∑' i, f h i) = _
  rw [← Summable.tsum_comm (f := f) sm]
  simp_rw [fun i => (col i).tsum_eq]
  rw [total, ← tsum_div_const]
  apply tsum_congr
  intro i
  rw [div_div, mul_comm]
end
end Fib267.Appendix

/- Means -/
open Real
open scoped goldenRatio
namespace Fib267.Appendix
noncomputable section
open Finset

variable {n : ℕ → ℕ} {D K Q M a L : ℕ}
lemma massFinite (hd : Dyadic (Set.range n) D) (s : ℕ) (hs : 0 < s)
    (F : Finset ℕ) (hf : ∀ b ∈ F, b ∈ Set.range n ∧ s ≤ b)
    (f : ℕ → ℝ) (B : ℝ) (hb : 0 ≤ B)
    (bnd : ∀ b ∈ F, f b * b ≤ B) :
    ∑ b ∈ F, f b ≤ B*(2*D/s) := by
  let k := F.sup id
  have h (b) (h : b ∈ F) : b < 2^k*s :=
    ((show b ≤ k from le_sup (f := id) h).trans_lt Nat.lt_two_pow_self).trans_le
      (Nat.le_mul_of_pos_right _ hs)
  have e := (dyadicFinite hd k s hs F (fun b h' =>
    ⟨(hf b h').1,(hf b h').2,h b h'⟩)).2
  apply le_trans _ (mul_le_mul_of_nonneg_left e hb)
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro b h'
  have pb : (0:ℝ) < b := by exact_mod_cast hs.trans_le (hf b h').2
  rw [mul_one_div]
  exact (le_div_iff₀ pb).mpr (bnd b h')

lemma centerBound (_m : 0 < M) (aa : a < M) (l : 0 < L) {j : ℕ} (jj : j < L) :
    a+M*(j+1) ≤ 2*M*L := by
  have h := Nat.mul_le_mul_left M (show j+1 ≤ L by omega)
  have := Nat.le_mul_of_pos_right M l
  rw [mul_assoc]; omega

lemma centerMono (q : 0 < Q) (m : 0 < M) (a : ℕ) : StrictMono (center Q M a) := by
  intro i j h
  exact Nat.mul_lt_mul_of_pos_left
    (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (Nat.succ_lt_succ h) m) a) q

-- Distinct positive multiples of b, all bounded by U.
lemma byMultiples (F : Finset ℕ) (H : ℕ → ℕ) (b U : ℕ) (pb : 0 < b)
    (h : ∀ j ∈ F, 0 < H j ∧ H j ≤ U ∧ b ∣ H j)
    (inj : Set.InjOn H F) : F.card*b ≤ U := by
  have e := offsetCount b U pb (F.image H) (by
    intro u hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
    exact h j hj)
  rw [card_image_of_injOn inj] at e
  exact (Nat.le_div_iff_mul_le pb).mp e

def hitsAt (b : ℕ) (H : ℕ → ℕ) (L : ℕ) :=
  (range L).filter (fun j => atom b (H j) ≠ 0)

lemma atomCount (b : ℕ) (pb : 0 < b) (H : ℕ → ℕ) (L : ℕ) :
    ∑ j ∈ range L, |(atom b (H j) : ℝ)| = ((hitsAt b H L).card : ℝ) := by
  rw [← sum_filter_of_ne (p := fun j => atom b (H j) ≠ 0)
    (by intro i _ h; contrapose! h; simp [h])]
  exact (sum_congr rfl (g := fun _ => (1:ℝ)) fun i hi =>
    (atom_info pb (mem_filter.mp hi).2).2.2).trans (by simp [hitsAt])

lemma futureCounts (q : 0 < Q) (m : 0 < M) (aa : a < M) (l : 0 < L)
    (d b : ℕ) (pb : 0 < b) :
    let c := (hitsAt b (fun j => center Q M a j + (d+1)) L).card
    c*b ≤ Q*(2*M*L)+(d+1) ∧ c*b ≤ (2*M*L)*(d+1)+b := by
  let H := fun j => center Q M a j + (d+1)
  let F := hitsAt b H L
  have bd (j) (hj : j ∈ F) := centerBound m aa l (mem_range.mp (mem_filter.mp hj).1)
  have hit (j) (hj : j ∈ F) := atom_info pb (mem_filter.mp hj).2
  have inj : Function.Injective H :=
    (show StrictMono H from fun _ _ h => Nat.add_lt_add_right (centerMono q m a h) _).injective
  constructor
  · apply byMultiples F H b _ pb _ inj.injOn
    intro j hj
    exact ⟨pb.trans_le (hit j hj).1,Nat.add_le_add_right (Nat.mul_le_mul_left Q (bd j hj)) _,
      (hit j hj).2.1⟩
  · by_cases emp : F.Nonempty
    · obtain ⟨i,hi⟩ := emp
      let g := b.gcd Q
      have pg := Nat.gcd_pos_of_pos_left Q pb
      have dv : g ∣ b := Nat.gcd_dvd_left _ _
      have gd : g ∣ d+1 := (Nat.dvd_add_iff_right
        (dvd_mul_of_dvd_left (Nat.gcd_dvd_right b Q) (a+M*(i+1)))).mpr
          (dvd_trans dv (hit i hi).2.1)
      let f := fun j => a + M*(j+1)
      have fi : Function.Injective f :=
        fun i j e => (centerMono q m a).injective (congrArg (fun z => Q*z) e)
      have z := countPlus Q b (d+1) (2*M*L) pb (F.image f)
        (by intro x hx; obtain ⟨j,hj,rfl⟩ := mem_image.mp hx; exact bd j hj)
        (by intro x hx; obtain ⟨j,hj,rfl⟩ := mem_image.mp hx; exact (hit j hj).2.1)
      rw [card_image_of_injective _ fi] at z
      calc
        _ ≤ (2*M*L/(b/g)+1)*b := Nat.mul_le_mul_right b z
        _ = 2*M*L/(b/g)*(b/g)*g + b := by rw [mul_assoc _ (b/g),Nat.div_mul_cancel dv,add_mul,one_mul]
        _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul (Nat.div_mul_le_self _ _)
          (Nat.le_of_dvd (by omega : 0 < d+1) gd)) _
    · change F.card*b ≤ _
      simp [not_nonempty_iff_eq_empty.mp emp]

lemma pastCounts (q : 0 < Q) (m : 0 < M) (aa : a < M) (l : 0 < L)
    (d b : ℕ) (pb : 0 < b) :
    (hitsAt b (fun j => center Q M a j - d) L).card*b ≤ Q*(2*M*L) := by
  let F := hitsAt b (fun j => center Q M a j - d) L
  have hit (j) (hj : j ∈ F) :=
    atom_info (h := center Q M a j-d) pb (mem_filter.mp hj).2
  apply byMultiples F (fun j => center Q M a j-d) b _ pb
  · intro j hj
    exact ⟨pb.trans_le (hit j hj).1, (Nat.sub_le _ _).trans
      (Nat.mul_le_mul_left Q (centerBound m aa l (mem_range.mp (mem_filter.mp hj).1))),
        (hit j hj).2.1⟩
  · intro i hi j hj e
    have a1 := (hit i hi).1
    have a2 := (hit j hj).1
    change center Q M a i-d = center Q M a j-d at e
    exact (centerMono q m a).injective (by omega)
end
end Fib267.Appendix

/- Average -/
open Real Finset
namespace Fib267.Appendix
noncomputable section
variable {n : ℕ → ℕ} {D K Q M a L : ℕ}

def gain (D M : ℕ) : ℝ := (2*M+3 : ℝ)*(2*D)*2
def loss (D M : ℕ) : ℝ := (D:ℝ)*4 + 4*M*D

-- Uniform in the offset. Splitting at L absorbs the endpoint errors
-- without needing a logarithmic estimate for the count at scale L.
lemma futureAverage (pos : ∀ i, 0 < n i) (mono : StrictMono n)
    (hd : Dyadic (Set.range n) D) (per : GoodPeriod n K Q)
    (m : 0 < M) (aa : a < M) (long : K*Q ≤ L) (d : ℕ) :
    (∑ j ∈ range L, |(coeff n (center Q M a j + (d+1)) : ℝ) - coeff n (d+1)|) ≤
      ((L:ℝ)*gain D M / K)*((d:ℝ)+1) := by
  have pk := per.1
  have q := pk.trans_le per.2.1
  have l := (Nat.mul_pos pk q).trans_le long

  let H := fun j => center Q M a j + (d+1)
  let U := Q*(2*M*L)+(d+1)
  let F := (range (U+1)).image n
  let f := fun b j => |(atom b (H j) : ℝ) - atom b (d+1)|
  have mem {b} (hb : b ∈ F) : b ∈ Set.range n := by
    obtain ⟨i,_,e⟩ := mem_image.mp hb
    exact ⟨i,e⟩
  have zero (b) (hb : b ∈ F) (le : ¬ K ≤ b) (j) : f b j = 0 := by
    obtain ⟨i,rfl⟩ := mem hb
    have h := per.2.2.2.2 i (by omega)
    simp only [f,H,center,atom_shift (pos i) (dvd_mul_of_dvd_left h (a+M*(j+1)))
      (dvd_mul_of_dvd_left per.2.2.1 _), sub_self,abs_zero]
  have step (j) (hj : j ∈ range L) :
      |(coeff n (H j) : ℝ) - coeff n (d+1)| ≤ ∑ b ∈ F, f b j := by
    have hu : H j ≤ U := Nat.add_le_add_right
      (Nat.mul_le_mul_left Q (centerBound m aa l (mem_range.mp hj))) _
    rw [coeff_expand pos mono hu, coeff_expand pos mono (show d+1 ≤ U by unfold U;omega),
      ← Finset.sum_sub_distrib]
    unfold F
    rw [sum_image mono.injective.injOn]
    exact abs_sum_le_sum_abs _ _
  apply (sum_le_sum step).trans
  rw [sum_comm]
  let G := F.filter (fun b => K ≤ b)
  let B := (L:ℝ)*(2*M+3)*((d:ℝ)+1)
  have aux (b : ℕ) (hb : b ∈ G) :
      (∑ j ∈ range L, f b j)*b ≤
        (((hitsAt b H L).card:ℝ)*b) + L*((d:ℝ)+1) := by
    have pb := pk.trans_le (mem_filter.mp hb).2
    have hv : |(atom b (d+1):ℝ)| *b ≤ (d:ℝ)+1 := by
      by_cases bz : atom b (d+1) = 0
      · simp [bz]; positivity
      rw [(atom_info pb bz).2.2,one_mul]
      exact_mod_cast (atom_info pb bz).1
    have e := sum_le_sum (s := range L) (fun j _ =>
      abs_sub ((atom b (H j)):ℝ) ((atom b (d+1)):ℝ))
    rw [sum_add_distrib,atomCount b pb H L,sum_const,nsmul_eq_mul,card_range] at e
    apply (mul_le_mul_of_nonneg_right e (Nat.cast_nonneg b)).trans
    rw [add_mul,mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg L))
  rw [← sum_subset (filter_subset (fun b => K ≤ b) F)
    (by intro b hb h; exact sum_eq_zero fun j _ => zero b hb (fun e => h (mem_filter.mpr ⟨hb,e⟩)) j)]
  change ∑ b ∈ G, _ ≤ _
  rw [← sum_filter_add_sum_filter_not G (fun b => b ≤ L)]
  have small := massFinite hd K pk (G.filter (fun b => b ≤ L))
    (fun b hb => ⟨mem (mem_filter.mp (mem_filter.mp hb).1).1,(mem_filter.mp (mem_filter.mp hb).1).2⟩)
    (fun b => ∑ j ∈ range L, f b j) B (by unfold B; positivity) (by
      intro b hb
      obtain ⟨bg,bl⟩ := mem_filter.mp hb
      have pb := pk.trans_le (mem_filter.mp bg).2
      apply (aux b bg).trans
      have c : ((hitsAt b H L).card:ℝ)*b ≤ (2*M*(L:ℝ))*(d+1)+b := by
        exact_mod_cast (futureCounts q m aa l d b pb).2
      have bb : (b:ℝ) ≤ L := by exact_mod_cast bl
      unfold B
      linarith [show 0 ≤ (L:ℝ)*d by positivity,Nat.cast_nonneg (α := ℝ) L])
  have large := massFinite hd L l (G.filter (fun b => ¬ b ≤ L))
    (fun b hb => ⟨mem (mem_filter.mp (mem_filter.mp hb).1).1,le_of_lt (lt_of_not_ge (mem_filter.mp hb).2)⟩)
    (fun b => ∑ j ∈ range L, f b j) (Q*B) (by unfold B; positivity) (by
      intro b hb
      have bg := (mem_filter.mp hb).1
      have pb := pk.trans_le (mem_filter.mp bg).2
      apply (aux b bg).trans
      have c : ((hitsAt b H L).card:ℝ)*b ≤ (Q:ℝ)*(2*M*(L:ℝ))+(d+1) := by
        exact_mod_cast (futureCounts q m aa l d b pb).1
      have l1 : (1:ℝ) ≤ L := by exact_mod_cast l
      have q1 : (1:ℝ) ≤ Q := by exact_mod_cast q
      have h1 := mul_le_mul_of_nonneg_right l1 (show 0 ≤ (d:ℝ)+1 by positivity)
      have h2 := mul_le_mul_of_nonneg_right q1 (show 0 ≤ (L:ℝ)*(d+1) by positivity)
      unfold B
      linarith [show 0 ≤ (Q:ℝ)*L*M*d by positivity,show 0 ≤ (Q:ℝ)*L*(d+1) by positivity])
  apply (add_le_add small large).trans
  have kr : 0 < (K:ℝ) := by exact_mod_cast pk
  have lr : 0 < (L:ℝ) := by exact_mod_cast l
  have le : (K:ℝ)*Q ≤ L := by exact_mod_cast long
  have h3 : (Q:ℝ)*B*(2*D/L) ≤ B*(2*D/K) := by
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left le (show 0 ≤ B*D by unfold B; positivity)]
  apply (add_le_add le_rfl h3).trans
  unfold B gain
  exact le_of_eq (by ring)
end
end Fib267.Appendix

/- Back -/
open Real Finset
namespace Fib267.Appendix
noncomputable section
variable {n : ℕ → ℕ} {D K Q M a L : ℕ}

lemma pastAverage (pos : ∀ i, 0 < n i) (mono : StrictMono n)
    (hd : Dyadic (Set.range n) D) (per : GoodPeriod n K Q)
    (m : 0 < M) (aa : a < M) (long : K*Q ≤ L) (d : ℕ) :
    (∑ j ∈ range L, |(coeff n (center Q M a j - d) : ℝ)|) ≤
      (L:ℝ)*loss D M * K^2 := by
  have pk := per.1
  have q := pk.trans_le per.2.1
  have l := (Nat.mul_pos pk q).trans_le long
  let H := fun j => center Q M a j - d
  let U := Q*(2*M*L)
  let F := (range (U+1)).image n
  let f := fun b => ((hitsAt b H L).card:ℝ)
  have mem {b} (hb : b ∈ F) : b ∈ Set.range n ∧ 0 < b := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    exact ⟨⟨i,rfl⟩,pos i⟩
  have step (j) (hj : j ∈ range L) :
      |(coeff n (H j) : ℝ)| ≤ ∑ b ∈ F, |(atom b (H j):ℝ)| := by
    have hu : H j ≤ U := (Nat.sub_le _ _).trans
      (Nat.mul_le_mul_left Q (centerBound m aa l (mem_range.mp hj)))
    rw [coeff_expand pos mono hu]
    unfold F
    rw [sum_image mono.injective.injOn]
    exact abs_sum_le_sum_abs _ _
  apply (sum_le_sum step).trans
  rw [sum_comm, show (∑ b ∈ F, ∑ j ∈ range L, |(atom b (H j):ℝ)|) = ∑ b ∈ F, f b from
    sum_congr rfl fun b hb => atomCount b (mem hb).2 H L]
  rw [← sum_filter_add_sum_filter_not F (fun b => b < Q)]
  let G := F.filter fun b => b < Q
  have small := (dyadicFinite hd (3*K^2) 1 (by decide) G (by
    intro b hb
    obtain ⟨bf,bq⟩ := mem_filter.mp hb
    exact ⟨(mem bf).1,(mem bf).2,by rw [mul_one]; exact bq.trans_le per.2.2.2.1⟩)).1
  have one : (1:ℝ) ≤ K := by exact_mod_cast pk
  have s : (∑ b ∈ G, f b) ≤ (D:ℝ)*(3*K^2)*L := by
    apply (sum_le_sum (g := fun _ => (L:ℝ)) (s := G) (f := f) (by
      intro b _
      have le : (hitsAt b H L).card ≤ L := (card_le_card (filter_subset _ _)).trans (card_range L).le
      unfold f
      exact Nat.cast_le.mpr le)).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast small) (Nat.cast_nonneg L)
  have large := massFinite hd Q q (F.filter (fun b => ¬ b < Q))
    (fun b hb => ⟨(mem (mem_filter.mp hb).1).1,le_of_not_gt (mem_filter.mp hb).2⟩)
    f ((Q:ℝ)*(2*M*L)) (by positivity) (by
      intro b hb
      unfold f H
      exact_mod_cast pastCounts q m aa l d b (mem (mem_filter.mp hb).1).2)
  rw [show (Q:ℝ)*(2*M*L)*(2*D/Q) = 4*M*L*D by field_simp; ring] at large
  apply (add_le_add s large).trans
  unfold loss
  nlinarith only [mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ (K:ℝ)^2 by nlinarith)
    (show 0 ≤ 4*(M:ℝ)*L*D by positivity),show 0 ≤ (D:ℝ)*K^2*L by positivity]
end
end Fib267.Appendix

/- Series -/
open Real Finset
open scoped goldenRatio
namespace Fib267.Appendix
noncomputable section
variable {n : ℕ → ℕ}

lemma futureSeries (pos : ∀ i, 0 < n i) (mono : StrictMono n) (N : ℕ) :
    HasSum (fun d : ℕ => ((coeff n (N+(d+1)):ℝ)-coeff n (d+1))*x^(d+1))
      (futureDiff n N / √5) := by
  have h := indexSeries pos mono
  have t (k : ℕ) : HasSum (fun d => (coeff n (d+k):ℝ)*x^(d+k)) (total n / √5 - ∑ i ∈ range k, (coeff n i:ℝ)*x^i) := by
    apply (hasSum_nat_add_iff (f := fun i => (coeff n i:ℝ)*x^i) k).mpr
    rw [sub_add_cancel]
    exact h
  have first := t 1
  simp only [sum_range_one,coeff_zero pos,Int.cast_zero,zero_mul,sub_zero] at first
  have hsub := ((t (N+1)).mul_left (φ^N)).sub first
  have eq : φ^N * (∑ i ∈ range (N+1), (coeff n i:ℝ)*x^i) = pref (coeff n) N φ := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    have l : i ≤ N := by simpa using mem_range.mp hi
    rw [x, inv_pow, pow_sub₀ φ goldenRatio_ne_zero l]
    ring
  rw [mul_sub,eq] at hsub
  convert hsub using 1
  · funext d
    rw [show d+(N+1) = N+(d+1) by omega,pow_add x N,x, inv_pow φ N]
    have hn := goldenRatio_ne_zero
    field_simp
  · unfold futureDiff
    field_simp

lemma matrixBound (s : Finset ℕ) (u : ℕ → ℕ → ℝ) (hu : ∀ j d, 0 ≤ u j d)
    (a : ℝ) (g : ℕ → ℝ) (hg : Summable g)
    (bound : ∀ d, ∑ j ∈ s, u j d ≤ a*g d) :
    (∀ j ∈ s, Summable (u j)) ∧ (∑ j ∈ s, ∑' d, u j d) ≤ a*(∑' d, g d) := by
  have h := Summable.of_nonneg_of_le (fun d => sum_nonneg fun j _ => hu j d)
    bound (hg.mul_left a)
  have row : ∀ j ∈ s, Summable (u j) := fun j hj =>
    Summable.of_nonneg_of_le (hu j) (fun d => single_le_sum (fun i _ => hu i d) hj) h
  refine ⟨row,?_⟩
  rw [← Summable.tsum_finsetSum row, ← tsum_mul_left]
  exact h.tsum_le_tsum bound (hg.mul_left a)

def before (n : ℕ → ℕ) (N d : ℕ) := |(coeff n (N-d):ℝ)| * x^d

lemma pastControl (N : ℕ) (y : ℝ) (h : Summable (before n N)) :
    |pastDiff n y N| ≤ 2*|y| + √5*(∑' d, before n N d) := by
  have e : |ψ| = x := by rw [show ψ = -x by rw [x,inv_goldenRatio,neg_neg],abs_neg,abs_of_pos xpos]
  have pp : |pref (coeff n) N ψ| ≤ ∑' d, before n N d := by
    unfold pref
    rw [← sum_range_reflect]
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (h.sum_le_tsum (range (N+1)) (fun d _ => mul_nonneg (abs_nonneg _) (pow_nonneg xpos.le _)))
    apply sum_le_sum
    intro d hd
    rw [abs_mul,abs_pow,e,Nat.add_sub_cancel, Nat.sub_sub_self (show d ≤ N by simpa using mem_range.mp hd)]
  unfold pastDiff
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  rw [abs_mul,abs_pow,e,abs_mul, abs_of_nonneg (sqrt_nonneg _)]
  linarith only [mul_le_mul_of_nonneg_left pp (sqrt_nonneg 5),
    mul_le_mul_of_nonneg_left (pow_le_one₀ xpos.le xlt.le (n := N)) (abs_nonneg y)]
end
end Fib267.Appendix

/- Power -/
open Real Finset
namespace Fib267.Appendix
noncomputable section
variable {n : ℕ → ℕ}

def rho : ℝ := √(√x)
lemma rhoPos : 0 < rho := sqrt_pos.mpr (sqrt_pos.mpr xpos)
lemma rhoFour : rho^4 = x := by
  rw [rho,show 4 = 2*2 by decide,pow_mul,sq_sqrt (sqrt_nonneg _),sq_sqrt xpos.le]
lemma rhoLt : rho < 1 := by
  by_contra! bad
  exact xlt.not_ge (rhoFour ▸ (one_le_pow₀ bad (n := 4)) : 1 ≤ x)

def weight (d : ℕ) := ((d:ℝ)+1)*rho^(d+1)
lemma weightSum : Summable weight := by
  have h := summable_pow_mul_geometric_of_norm_lt_one 1 (r := rho)
    (by rw [Real.norm_eq_abs,abs_of_pos rhoPos];exact rhoLt)
  have g := (h.add (summable_geometric_of_lt_one rhoPos.le rhoLt)).mul_right rho
  convert g using 1
  funext d
  simp only [weight,pow_succ]
  ring

def after (n : ℕ → ℕ) (N d : ℕ) :=
  |(coeff n (N+(d+1)):ℝ)-coeff n (d+1)| * rho^(d+1)
lemma afterPos (n : ℕ → ℕ) (N d : ℕ) : 0 ≤ after n N d :=
  mul_nonneg (abs_nonneg _) (pow_nonneg rhoPos.le _)

-- A nonzero integer coefficient has magnitude at least one.
lemma fourth (a b : ℤ) (k : ℕ) :
    |(a:ℝ)-b| * x^k ≤ (|(a:ℝ)-b| * rho^k)^4 := by
  by_cases e : a = b
  · simp [e]
  have p : (1:ℤ) ≤ |a-b| := by rw [le_abs]; omega
  have h : (1:ℝ) ≤ |(a:ℝ)-b| := by exact_mod_cast p
  rw [mul_pow,← pow_mul,mul_comm k 4,pow_mul,rhoFour]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ h (by decide)) (pow_nonneg xpos.le _)

lemma futureControl (pos : ∀ i, 0 < n i) (mono : StrictMono n) (N : ℕ)
    (h : Summable (after n N)) :
    |futureDiff n N| ≤ √5*(∑' d, after n N d)^4 := by
  let S := ∑' d, after n N d
  have r := futureSeries pos mono N
  have rn := r.summable.abs
  simp only [← Real.norm_eq_abs] at rn
  have z := norm_tsum_le_tsum_norm rn
  rw [r.tsum_eq,Real.norm_eq_abs,abs_div,abs_of_nonneg (sqrt_nonneg _)] at z
  rw [mul_comm,← div_le_iff₀ (show 0 < √5 by positivity)]
  apply z.trans
  rw [show S^4 = ∑' d, after n N d * S^3 by rw [tsum_mul_right]; change S^4 = S*S^3; ring]
  apply rn.tsum_le_tsum _ (h.mul_right _)
  intro d
  rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos xpos]
  apply (fourth _ _ _).trans
  change (after n N d)^4 ≤ _
  rw [show (after n N d)^4 = after n N d * (after n N d)^3 by ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (afterPos n N d)
    (h.le_tsum d (fun i _ => afterPos n N i)) _) (afterPos n N d)
end
end Fib267.Appendix

/- Score -/
open Real Finset
namespace Fib267.Appendix
noncomputable section

lemma manyLow (L : ℕ) (l : 0 < L) (R : ℕ → ℝ) (p : ∀ j, 0 ≤ R j)
    (C : ℝ) (c : 0 ≤ C) (h : ∑ j ∈ range L, R j ≤ L*C) :
    ∃ F ⊆ range L, 3*L < 4*F.card ∧ ∀ j ∈ F, R j ≤ 4*C+1 := by
  classical
  let F := (range L).filter fun j => R j ≤ 4*C+1
  let G := (range L).filter fun j => ¬ R j ≤ 4*C+1
  refine ⟨F,filter_subset _ _,?_,fun j hj => (mem_filter.mp hj).2⟩
  have h1 : ∑ _j ∈ G, (4*C+1) ≤ L*C :=
    (sum_le_sum (g := R) (fun j hj => (lt_of_not_ge (mem_filter.mp hj).2).le)).trans
      ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ => p j)).trans h)
  rw [sum_const,nsmul_eq_mul] at h1
  have e : F.card + G.card = L :=
    (card_filter_add_card_filter_not (s := range L) (fun j => R j ≤ 4*C+1)).trans (card_range L)
  by_contra! bad
  have h2 : (L:ℝ) ≤ 4*G.card := by exact_mod_cast (show L ≤ 4*G.card by omega)
  have h3 : (0:ℝ) < G.card := by exact_mod_cast (show 0 < G.card by omega)
  linarith only [h3,h1,mul_le_mul_of_nonneg_right h2 c]

lemma smallProduct (A P B k y u v ε : ℝ) (pa : 0 ≤ A) (pp : 0 ≤ P)
    (pk : 1 ≤ k) (hs : A*k + P/k^2 ≤ B)
    (hu : |u| ≤ √5*A^4) (hv : |v| ≤ 2*|y|+√5*P)
    (he : 0 < ε) (big : (√5*B^4)*(2*|y|+√5*B)/ε < k) :
    |u| * |v| < ε := by
  have kp : 0 < k := by linarith
  have a : A*k ≤ B := (le_add_of_nonneg_right (by positivity)).trans hs
  have b : P ≤ B*k^2 := (div_le_iff₀ (by positivity)).mp
    ((le_add_of_nonneg_left (by positivity)).trans hs)
  have f : |u| * k^4 ≤ √5*B^4 := by
    apply (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ k^4)).trans
    rw [mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) a _) (by positivity)
  have g : |v| ≤ (2*|y|+√5*B)*k^2 := by
    apply hv.trans
    rw [add_mul,mul_assoc (√5)]
    exact add_le_add (le_mul_of_one_le_right (by positivity) (one_le_pow₀ pk))
      (mul_le_mul_of_nonneg_left b (by positivity))
  have d := (div_lt_iff₀ he).mp big
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ k^4)
  calc
    _ = (|u| * k^4)*|v| := by ring
    _ ≤ (√5*B^4)*((2*|y|+√5*B)*k^2) := mul_le_mul f g (abs_nonneg _) (by positivity)
    _ = (√5*B^4)*(2*|y|+√5*B)*k^2 := by ring
    _ < k*ε*k^2 := mul_lt_mul_of_pos_right d (by positivity)
    _ ≤ ε*k^4 := by
      rw [show k*ε*k^2 = ε*k^3 by ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pk (by decide)) he.le
end
end Fib267.Appendix

/- Return -/
open Real Finset
namespace Fib267.Appendix
noncomputable section

theorem productEstimate {n : ℕ → ℕ} {D : ℕ} (pos : ∀ i, 0 < n i)
    (mono : StrictMono n) (hd : Dyadic (Set.range n) D) (y : ℝ) :
    ProductEstimate n y := by
  intro M m ε he
  let C := gain D M * (∑' d, weight d) + loss D M * (∑' d : ℕ, x^d)
  have c : 0 ≤ C := by
    have w : 0 ≤ ∑' d, weight d := tsum_nonneg fun d =>
      mul_nonneg (by positivity) (pow_nonneg rhoPos.le _)
    have z : 0 ≤ ∑' d : ℕ, x^d := tsum_nonneg fun d => pow_nonneg xpos.le _
    unfold C gain loss
    positivity
  let B := 4*C+1
  obtain ⟨k₀,hk⟩ := exists_nat_gt ((√5*B^4)*(2*|y|+√5*B)/ε)
  refine ⟨k₀,?_⟩
  intro K k Q per a aa
  refine ⟨K*Q,?_⟩
  intro L long
  have pk := per.1
  have l := (Nat.mul_pos pk (pk.trans_le per.2.1)).trans_le long
  have kp : (1:ℝ) ≤ K := by exact_mod_cast pk
  let N := center Q M a
  let A := fun j => ∑' d, after n (N j) d
  let P := fun j => ∑' d, before n (N j) d
  have pa (j) : 0 ≤ A j := tsum_nonneg (afterPos n (N j))
  have bp (j d) : 0 ≤ before n (N j) d := mul_nonneg (abs_nonneg _) (pow_nonneg xpos.le _)
  have pp (j) : 0 ≤ P j := tsum_nonneg (bp j)
  have fw := matrixBound (range L) (fun j => after n (N j)) (fun j => afterPos n (N j))
    (L*gain D M/K) weight weightSum (by
      intro d
      unfold after weight N
      rw [← sum_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (futureAverage pos mono hd per m aa long d)
        (pow_nonneg rhoPos.le _))
  have bw := matrixBound (range L) (fun j => before n (N j)) bp
    (L*loss D M*K^2) (fun d => x^d) (summable_geometric_of_lt_one xpos.le xlt) (by
      intro d
      unfold before N
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (pastAverage pos mono hd per m aa long d)
        (pow_nonneg xpos.le _))
  let R := fun j => A j*K + P j/K^2
  have bound : ∑ j ∈ range L, R j ≤ L*C := by
    unfold R A P
    rw [sum_add_distrib,← sum_mul,show (∑ j ∈ range L, (∑' d, before n (N j) d)/(K:ℝ)^2) = (∑ j ∈ range L, ∑' d, before n (N j) d)/(K:ℝ)^2 by simp only [div_eq_mul_inv,sum_mul]]
    apply (add_le_add (mul_le_mul_of_nonneg_right fw.2 (Nat.cast_nonneg K))
      (div_le_div_of_nonneg_right bw.2 (sq_nonneg (K:ℝ)))).trans
    unfold C
    apply le_of_eq
    field_simp
  obtain ⟨F,sub,large,good⟩ := manyLow L l R
    (fun j => add_nonneg (mul_nonneg (pa j) (Nat.cast_nonneg _))
      (div_nonneg (pp j) (sq_nonneg _))) C c bound
  refine ⟨F,sub,large,?_⟩
  intro j hj
  exact smallProduct (A j) (P j) B K y _ _ ε (pa j) (pp j) kp (good j hj)
    (futureControl pos mono (N j) (fw.1 j (sub hj)))
    (pastControl (N j) y (bw.1 j (sub hj))) he (hk.trans_le (Nat.cast_le.mpr k))

theorem returnBound : ReturnBound :=
  fun n pos mono _ hd => productEstimate pos mono hd (total n)

theorem ratioGapOfIsolation (isolation : IsolationBound)
    (n : ℕ → ℕ) (pos : ∀ i, 0 < n i) (mono : StrictMono n)
    (r : ℝ) (hr : 1 < r) (gap : ∀ i, r ≤ (n (i+1) : ℝ) / n i) :
    Irrational (∑' i, (1 : ℝ) / Nat.fib (n i)) :=
  ratioGapOfEstimates returnBound isolation n pos mono r hr gap

theorem fieldIffOfIsolation {n : ℕ → ℕ} {D : ℕ}
    (pos : ∀ i, 0 < n i) (mono : StrictMono n) (hd : Dyadic (Set.range n) D)
    (iso : ¬ EventuallyDoubling (Set.range n) → ∀ y : ℝ, WindowEstimate n y) :
    InField (total n) ↔ EventuallyDoubling (Set.range n) :=
  fieldIffOfEstimates n mono (productEstimate pos mono hd) iso
end
end Fib267.Appendix

namespace Fib267.Appendix
theorem frequentExactReturn {n : ℕ → ℕ} {D : ℕ} (pos : ∀ i, 0 < n i)
    (mono : StrictMono n) (hd : Dyadic (Set.range n) D)
    (y : ℝ) (w : ℤ) (hw : w ≠ 0) (pair : Pair (w*total n) (w*y))
    (M : ℕ) (m : 0 < M) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ Q, GoodPeriod n K Q → ∀ a : ℕ, a < M →
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∃ F : Finset ℕ, F ⊆ Finset.range L ∧
      3*L < 4*F.card ∧ ∀ j ∈ F,
        futureDiff n (center Q M a j) = 0 ∧ pastDiff n y (center Q M a j) = 0 := by
  have nz : (w : ℝ) ≠ 0 := by exact_mod_cast hw
  obtain ⟨K₀,h⟩ := productEstimate pos mono hd y M m (1 / (w:ℝ)^2) (by positivity)
  refine ⟨K₀,?_⟩
  intro K k Q per a aa
  obtain ⟨L₀,b⟩ := h K k Q per a aa
  refine ⟨L₀,?_⟩
  intro L l
  obtain ⟨F,sub,big,s⟩ := b L l
  exact ⟨F,sub,big,fun j hj => zeroDiscrepancy n _ w hw y pair (s j hj)⟩
end Fib267.Appendix


/- Reflect -/
open Real Finset
open scoped goldenRatio
namespace Fib267.Appendix
noncomputable section
variable {n : ℕ → ℕ} {D K Q M a L : ℕ}
lemma reverseAtom {b N : ℕ} (pb : 0 < b) (per : 2*b ∣ N) (four : 4 ∣ N) (d : ℕ) (h : d ≤ N) :
    (atom b (N-d):ℝ) = (-1:ℝ)^d * atom b d := by
  have aux (u v : ℕ) (e : u+v = N) (nz : atom b u ≠ 0) :
      (atom b v:ℝ) = (-1:ℝ)^u * atom b u := by
    obtain ⟨j,rfl⟩ := of_not_not (fun h => nz (atom_miss h) : ¬¬ OddHit b u)
    obtain ⟨m,rfl⟩ := per
    have ev : Even (b*m) := by
      obtain ⟨l,hl⟩ := four
      rw [mul_assoc] at hl
      exact ⟨l,by omega⟩
    have lt : j < m := by
      by_contra! bad
      have := Nat.mul_le_mul_right b (show 2*m+1 ≤ 2*j+1 by omega)
      rw [add_mul,one_mul,mul_assoc,mul_comm m b] at this
      rw [mul_assoc 2 b m] at e; omega
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ m from lt)
    have vv : v = (2*k+1)*b := by rw [hk] at e; nlinarith
    have es : Even (b*m+2*(b*j)) := ev.add (even_two_mul _)
    rw [show b*m+2*(b*j) = (2*j+1)*b+b*j+b*k by rw [hk];ring] at es
    rw [vv,atom_hit pb,atom_hit pb]
    push_cast
    rw [← pow_add]
    have z := es.neg_one_pow (α := ℝ)
    rw [pow_add] at z
    have w : (-1:ℝ)^(b*k)*(-1)^(b*k) = 1 := by rw [← pow_add,← two_mul,(even_two_mul _).neg_one_pow]
    have zz := congrArg (fun t : ℝ => t * (-1)^(b*k)) z
    rw [mul_assoc,w,mul_one,one_mul] at zz
    exact zz.symm
  · by_cases nz : atom b d = 0
    · by_cases nz' : atom b (N-d) = 0
      · simp [nz,nz']
      have := aux (N-d) d (by omega) nz'
      simp [nz,nz'] at this
    exact aux d (N-d) (by omega) nz

lemma retroCount (q : 0 < Q) (m : 0 < M) (aa : a < M) (l : 0 < L)
    (d b : ℕ) (pb : 0 < b) :
    let c := (hitsAt b (fun j => center Q M a j - (d+1)) L).card
    c*b ≤ Q*(2*M*L)+(d+1) ∧ c*b ≤ (2*M*L)*(d+1)+b := by
  let H := fun j => center Q M a j - (d+1)
  let F := hitsAt b H L
  have bd (j) (hj : j ∈ F) := centerBound m aa l (mem_range.mp (mem_filter.mp hj).1)
  have hit (j) (hj : j ∈ F) := atom_info (h := H j) pb (mem_filter.mp hj).2
  have recov (j) (hj : j ∈ F) : d+1 ≤ center Q M a j := by
    have t := (hit j hj).1
    unfold H at t
    omega
  refine ⟨(pastCounts q m aa l (d+1) b pb).trans (Nat.le_add_right _ _),?_⟩
  by_cases emp : F.Nonempty
  · obtain ⟨i,hi⟩ := emp
    let g := b.gcd Q
    have dv : g ∣ b := Nat.gcd_dvd_left _ _
    have gd : g ∣ d+1 := by
      have z : g ∣ center Q M a i := dvd_mul_of_dvd_left (Nat.gcd_dvd_right b Q) _
      rw [← Nat.sub_add_cancel (recov i hi)] at z
      exact (Nat.dvd_add_iff_right (dvd_trans dv (hit i hi).2.1)).mpr z
    let f := fun j => a + M*(j+1)
    have fi : Function.Injective f :=
      fun i j e => (centerMono q m a).injective (congrArg (fun z => Q*z) e)
    have z := countMinus Q b (d+1) (2*M*L) pb (F.image f)
      (by intro x hx; obtain ⟨j,hj,rfl⟩ := mem_image.mp hx; exact bd j hj)
      (by intro x hx; obtain ⟨j,hj,rfl⟩ := mem_image.mp hx; exact ⟨recov j hj,(hit j hj).2.1⟩)
    rw [card_image_of_injective _ fi] at z
    calc
      _ ≤ (2*M*L/(b/g)+1)*b := Nat.mul_le_mul_right b z
      _ = 2*M*L/(b/g)*(b/g)*g + b := by rw [mul_assoc _ (b/g),Nat.div_mul_cancel dv,add_mul,one_mul]
      _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul (Nat.div_mul_le_self _ _)
        (Nat.le_of_dvd (by omega : 0 < d+1) gd)) _
  · change F.card*b ≤ _
    simp [not_nonempty_iff_eq_empty.mp emp]
end
end Fib267.Appendix

/- Retro -/
open Real Finset
namespace Fib267.Appendix
noncomputable section
variable {n : ℕ → ℕ} {D K Q M a L : ℕ}

lemma retroAverage (pos : ∀ i, 0 < n i) (mono : StrictMono n)
    (hd : Dyadic (Set.range n) D) (per : GoodPeriod n K Q)
    (m : 0 < M) (aa : a < M) (long : K*Q ≤ L) (d : ℕ) :
    (∑ j ∈ (range L).filter (fun j => d+1 ≤ center Q M a j), |(coeff n (center Q M a j - (d+1)) : ℝ) - (-1:ℝ)^(d+1)*coeff n (d+1)|) ≤
      ((L:ℝ)*gain D M / K)*((d:ℝ)+1) := by
  have pk := per.1
  have q := pk.trans_le per.2.1
  have l := (Nat.mul_pos pk q).trans_le long

  let T := (range L).filter (fun j => d+1 ≤ center Q M a j)
  let H := fun j => center Q M a j - (d+1)
  let U := Q*(2*M*L)+(d+1)
  let F := (range (U+1)).image n
  let f := fun b j => |(atom b (H j) : ℝ) - (-1:ℝ)^(d+1)*atom b (d+1)|
  have mem {b} (hb : b ∈ F) : b ∈ Set.range n := by
    obtain ⟨i,_,e⟩ := mem_image.mp hb
    exact ⟨i,e⟩
  have zero (b) (hb : b ∈ F) (le : ¬ K ≤ b) (j) (hj : j ∈ T) : f b j = 0 := by
    obtain ⟨i,rfl⟩ := mem hb
    have h := per.2.2.2.2 i (by omega)
    simp only [f,H,center,reverseAtom (pos i) (dvd_mul_of_dvd_left h (a+M*(j+1)))
      (dvd_mul_of_dvd_left per.2.2.1 _) (d+1) (mem_filter.mp hj).2, sub_self,abs_zero]
  have step (j) (hj : j ∈ T) :
      |(coeff n (H j) : ℝ) - (-1:ℝ)^(d+1)*coeff n (d+1)| ≤ ∑ b ∈ F, f b j := by
    have hu : H j ≤ U := (Nat.sub_le _ _).trans ((Nat.mul_le_mul_left Q (centerBound m aa l (mem_range.mp (mem_filter.mp hj).1))).trans (Nat.le_add_right _ _))
    rw [coeff_expand pos mono hu, coeff_expand pos mono (show d+1 ≤ U by unfold U;omega),
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    unfold F
    rw [sum_image mono.injective.injOn]
    exact abs_sum_le_sum_abs _ _
  apply (sum_le_sum step).trans
  rw [sum_comm]
  let G := F.filter (fun b => K ≤ b)
  let B := (L:ℝ)*(2*M+3)*((d:ℝ)+1)
  have aux (b : ℕ) (hb : b ∈ G) :
      (∑ j ∈ T, f b j)*b ≤
        (((hitsAt b H L).card:ℝ)*b) + L*((d:ℝ)+1) := by
    have pb := pk.trans_le (mem_filter.mp hb).2
    have hv : |(atom b (d+1):ℝ)| *b ≤ (d:ℝ)+1 := by
      by_cases bz : atom b (d+1) = 0
      · simp [bz]; positivity
      rw [(atom_info pb bz).2.2,one_mul]
      exact_mod_cast (atom_info pb bz).1
    have e := sum_le_sum (s := range L) (fun j _ =>
      abs_sub ((atom b (H j)):ℝ) ((-1:ℝ)^(d+1)*atom b (d+1)))
    simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] at e
    rw [sum_add_distrib,atomCount b pb H L,sum_const,nsmul_eq_mul,card_range] at e
    apply (mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (f := f b) (filter_subset _ (range L)) (by intro j _ _;exact abs_nonneg _)) (Nat.cast_nonneg b)).trans
    apply (mul_le_mul_of_nonneg_right e (Nat.cast_nonneg b)).trans
    rw [add_mul,mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg L))
  rw [← sum_subset (filter_subset (fun b => K ≤ b) F)
    (by intro b hb h; exact sum_eq_zero fun j hj => zero b hb (fun e => h (mem_filter.mpr ⟨hb,e⟩)) j hj)]
  change ∑ b ∈ G, _ ≤ _
  rw [← sum_filter_add_sum_filter_not G (fun b => b ≤ L)]
  have small := massFinite hd K pk (G.filter (fun b => b ≤ L))
    (fun b hb => ⟨mem (mem_filter.mp (mem_filter.mp hb).1).1,(mem_filter.mp (mem_filter.mp hb).1).2⟩)
    (fun b => ∑ j ∈ T, f b j) B (by unfold B; positivity) (by
      intro b hb
      obtain ⟨bg,bl⟩ := mem_filter.mp hb
      have pb := pk.trans_le (mem_filter.mp bg).2
      apply (aux b bg).trans
      have c : ((hitsAt b H L).card:ℝ)*b ≤ (2*M*(L:ℝ))*(d+1)+b := by
        exact_mod_cast (retroCount q m aa l d b pb).2
      have bb : (b:ℝ) ≤ L := by exact_mod_cast bl
      unfold B
      linarith [show 0 ≤ (L:ℝ)*d by positivity,Nat.cast_nonneg (α := ℝ) L])
  have large := massFinite hd L l (G.filter (fun b => ¬ b ≤ L))
    (fun b hb => ⟨mem (mem_filter.mp (mem_filter.mp hb).1).1,le_of_lt (lt_of_not_ge (mem_filter.mp hb).2)⟩)
    (fun b => ∑ j ∈ T, f b j) (Q*B) (by unfold B; positivity) (by
      intro b hb
      have bg := (mem_filter.mp hb).1
      have pb := pk.trans_le (mem_filter.mp bg).2
      apply (aux b bg).trans
      have c : ((hitsAt b H L).card:ℝ)*b ≤ (Q:ℝ)*(2*M*(L:ℝ))+(d+1) := by
        exact_mod_cast (retroCount q m aa l d b pb).1
      have l1 : (1:ℝ) ≤ L := by exact_mod_cast l
      have q1 : (1:ℝ) ≤ Q := by exact_mod_cast q
      have h1 := mul_le_mul_of_nonneg_right l1 (show 0 ≤ (d:ℝ)+1 by positivity)
      have h2 := mul_le_mul_of_nonneg_right q1 (show 0 ≤ (L:ℝ)*(d+1) by positivity)
      unfold B
      linarith [show 0 ≤ (Q:ℝ)*L*M*d by positivity,show 0 ≤ (Q:ℝ)*L*(d+1) by positivity])
  apply (add_le_add small large).trans
  have kr : 0 < (K:ℝ) := by exact_mod_cast pk
  have lr : 0 < (L:ℝ) := by exact_mod_cast l
  have le : (K:ℝ)*Q ≤ L := by exact_mod_cast long
  have h3 : (Q:ℝ)*B*(2*D/L) ≤ B*(2*D/K) := by
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left le (show 0 ≤ B*D by unfold B; positivity)]
  apply (add_le_add le_rfl h3).trans
  unfold B gain
  exact le_of_eq (by ring)
end
end Fib267.Appendix

/- Central -/
open Real Finset Filter
open scoped goldenRatio Topology
namespace Fib267.Appendix
noncomputable section
variable {n : ℕ → ℕ} {D K Q M a L : ℕ}
def revCost (n : ℕ → ℕ) (N d : ℕ) : ℝ :=
  if d+1 ≤ N then |(coeff n (N-(d+1)):ℝ) - (-1:ℝ)^(d+1)*coeff n (d+1)| * x^(d+1) else 0
lemma rcPos (n : ℕ → ℕ) (N d : ℕ) : 0 ≤ revCost n N d := by
  unfold revCost
  split
  · exact mul_nonneg (abs_nonneg _) (pow_nonneg xpos.le _)
  exact le_rfl
def baseline (n : ℕ → ℕ) (N : ℕ) :=
  total n * ψ^N / √5 + (∑ d ∈ range N, (coeff n (d+1):ℝ)*x^(d+1)) - total n / √5

lemma baseLimit (pos : ∀ i, 0 < n i) (mono : StrictMono n) :
    ∀ᶠ N in atTop, |baseline n N| < 1/4 := by
  have h := indexSeries pos mono
  have t : HasSum (fun d => (coeff n (d+1):ℝ)*x^(d+1)) (total n / √5) := by
    apply (hasSum_nat_add_iff (f := fun i => (coeff n i:ℝ)*x^i) 1).mpr
    simpa [coeff_zero pos] using h
  have p := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := ψ)
    (by rw [Real.norm_eq_abs,show ψ = -x by rw [x,inv_goldenRatio,neg_neg],abs_neg,abs_of_pos xpos]; exact xlt)
  have z := (((p.const_mul (total n)).div_const (√5)).add t.tendsto_sum_nat).sub_const (total n / √5)
  have hz : Tendsto (baseline n) atTop (𝓝 0) := by simpa [baseline] using! z
  exact (Metric.tendsto_nhds.mp hz _ (by norm_num : (0:ℝ)<1/4)).mono fun i hi => by simpa [Real.dist_eq] using hi

lemma revBound (n : ℕ → ℕ) (N : ℕ) :
    |pastDiff n (total n) N / √5 - coeff n N| ≤ |baseline n N| + ∑ d ∈ range N, revCost n N d := by
  let f := fun d : ℕ => (coeff n (N-(d+1)):ℝ)*ψ^(d+1) - (coeff n (d+1):ℝ)*x^(d+1)
  have pre : pref (coeff n) N ψ = (coeff n N:ℝ) +
      ∑ d ∈ range N, (coeff n (N-(d+1)):ℝ)*ψ^(d+1) := by
    unfold pref
    rw [← sum_range_reflect,sum_range_succ',add_comm]
    simp only [Nat.add_sub_cancel,Nat.sub_zero,Nat.sub_self,pow_zero,mul_one]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [Nat.sub_sub_self (mem_range.mp hi)]
  have eq : pastDiff n (total n) N / √5 - coeff n N = baseline n N + ∑ d ∈ range N, f d := by
    unfold baseline pastDiff f
    rw [pre,sum_sub_distrib]
    field_simp
    ring
  rw [eq]
  apply (abs_add_le _ _).trans
  apply add_le_add le_rfl
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro d hd
  have e : (-1:ℝ)^(d+1)*(-1)^(d+1) = 1 := by rw [← mul_pow];simp
  unfold revCost f
  rw [if_pos (show d+1 ≤ N from mem_range.mp hd),show ψ = (-1)*x by rw [x,inv_goldenRatio,neg_mul,one_mul,neg_neg],mul_pow]
  rw [show ∀ a b : ℝ, a*((-1)^(d+1)*x^(d+1))-b*x^(d+1) =
    (a-(-1)^(d+1)*b)*((-1)^(d+1)*x^(d+1)) by
      intro a b; rw [sub_mul,show (-1:ℝ)^(d+1)*b*((-1)^(d+1)*x^(d+1)) =
        (-1:ℝ)^(d+1)*(-1)^(d+1)*(b*x^(d+1)) by ring,e,one_mul]]
  simp [abs_mul,abs_pow,abs_of_pos xpos]
end
end Fib267.Appendix

/- Direct -/
open Real Finset Filter
namespace Fib267.Appendix
noncomputable section
variable {n : ℕ → ℕ} {D K Q M a L : ℕ}
lemma centralCoeff (pos : ∀ i, 0 < n i) (mono : StrictMono n)
    {N : ℕ} (four : 4 ∣ N) (hit : ∃ i, OddHit (n i) N) : 1 ≤ coeff n N := by
  obtain ⟨i,j,e⟩ := hit
  have bound : i ≤ N := (mono.id_le i).trans (e.symm ▸ Nat.le_mul_of_pos_left (n i) (by omega : 0 < 2*j+1))
  have ge (k) : (0:ℝ) ≤ atom (n k) N := by
    by_cases h : OddHit (n k) N
    · obtain ⟨l,hl⟩ := h
      rw [hl,atom_hit (pos k)]
      push_cast
      rw [(centralPositive _ _ _ four hl).2];norm_num
    simp [atom_miss h]
  have one : (atom (n i) N:ℝ) = 1 := by
    rw [e,atom_hit (pos i)]
    push_cast
    exact (centralPositive _ _ _ four e).2
  have z : (1:ℝ) ≤ coeff n N := by
    rw [coeff_expand pos mono le_rfl,← one]
    exact single_le_sum (fun k _ => ge k) (mem_range.mpr (by omega))
  exact_mod_cast z

def ManyIso (n : ℕ → ℕ) (Q M a : ℕ) : Prop :=
  ∀ L₀ : ℕ, ∃ L ≥ L₀, ∃ G : Finset ℕ, G ⊆ range L ∧
    L ≤ 4*G.card ∧ ∀ j ∈ G, Isolated n (total n) (center Q M a j)

lemma directIso (pos : ∀ i, 0 < n i) (mono : StrictMono n)
    (hd : Dyadic (Set.range n) D) (m : 0 < M) :
    ∀ᶠ K in atTop, ∀ Q, GoodPeriod n K Q → ∀ a, a < M →
    (∀ j, ∃ i, OddHit (n i) (center Q M a j)) → ManyIso n Q M a := by
  let w := fun d : ℕ => ((d:ℝ)+1)*x^(d+1)
  have sw : Summable w := by
    have h := summable_pow_mul_geometric_of_norm_lt_one 1 (r := x)
      (by rw [Real.norm_eq_abs,abs_of_pos xpos];exact xlt)
    convert (h.add (summable_geometric_of_lt_one xpos.le xlt)).mul_right x using 1
    funext d
    simp only [w,pow_succ]
    ring
  obtain ⟨k,hk⟩ := eventually_atTop.1 (baseLimit pos mono)
  obtain ⟨r,hr⟩ := exists_nat_gt (64*gain D M*(∑' d, w d))
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop r] with K kk kr
  intro Q per a aa hits L₀
  let L := max L₀ (K*Q)
  have pk := per.1
  have q := pk.trans_le per.2.1
  have long : K*Q ≤ L := le_max_right _ _
  let N := center Q M a
  have mt := matrixBound (range L) (fun j => revCost n (N j)) (fun j => rcPos n (N j))
    (L*gain D M/K) w sw (by
      intro d
      unfold revCost N w
      rw [← sum_filter,← sum_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (retroAverage pos mono hd per m aa long d) (pow_nonneg xpos.le _))
  let R := fun j => (∑' d, revCost n (N j) d)*8
  have b : ∑ j ∈ range L, R j ≤ L*(1/8:ℝ) := by
    unfold R
    rw [← sum_mul]
    apply (mul_le_mul_of_nonneg_right mt.2 (by norm_num : (0:ℝ) ≤ 8)).trans
    have z := hr.le.trans (Nat.cast_le.mpr kr)
    field_simp
    linarith only [mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α := ℝ) L),z]
  obtain ⟨F,sub,sz,good⟩ := manyLow L ((Nat.mul_pos pk q).trans_le long) R
    (fun j => mul_nonneg (tsum_nonneg (rcPos n (N j))) (by norm_num)) _ (by norm_num) b
  refine ⟨L,le_max_left _ _,F,sub,by omega,?_⟩
  intro j hj
  have four : 4 ∣ N j := dvd_mul_of_dvd_left per.2.2.1 _
  have c := centralCoeff pos mono four (hits j)
  left
  refine ⟨(coeff n (N j)).toNat,by omega,?_⟩
  rw [show ((coeff n (N j)).toNat:ℝ) = coeff n (N j) by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ coeff n (N j))]
  apply (revBound n (N j)).trans_lt
  have p := (mt.1 j (sub hj)).sum_le_tsum (range (N j)) (fun d _ => rcPos n (N j) d)
  have t := hk (N j) (kk.trans (per.2.1.trans (Nat.le_mul_of_pos_right _ (by positivity))))
  have g := good j hj
  unfold R at g
  linarith only [p,t,g]
end
end Fib267.Appendix

/- Record -/
open Real Finset Filter
namespace Fib267.Appendix
noncomputable section
variable {n : ℕ → ℕ} {D : ℕ}
def HighTwo (n : ℕ → ℕ) := ∀ k : ℕ, ∃ i, 2^k ∣ n i

lemma recordPeriod (pos : ∀ i, 0 < n i) (hi : HighTwo n) (K₀ : ℕ) :
    ∃ K ≥ K₀, ∃ Q, GoodPeriod n K Q ∧ ∀ j, ∃ i, OddHit (n i) (center Q 2 1 j) := by
  classical
  let k := K₀+2
  have ex : ∃ b, b ∈ Set.range n ∧ 2^k ∣ b := by
    obtain ⟨i,d⟩ := hi k
    exact ⟨_,⟨i,rfl⟩,d⟩
  obtain ⟨⟨i,ei⟩,dvd⟩ := Nat.find_spec ex
  rw [← ei] at dvd
  have low := Nat.le_of_dvd (pos i) dvd
  have low' := Nat.lt_two_pow_self (n := k)
  let K := n i - 1
  have kp : 0 < K := by unfold K k at *;omega
  have bk : n i = K+1 := by unfold K;omega
  obtain ⟨e,u,ou,eu⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.factorial_pos K).ne'
  have u0 : 0 < u := by obtain ⟨v,hv⟩ := ou;omega
  refine ⟨K,by unfold k at *;omega,n i*u,⟨kp,?_,?_,?_,?_⟩,?_⟩
  · exact (show K ≤ n i by omega).trans (Nat.le_mul_of_pos_right _ u0)
  · exact dvd_mul_of_dvd_left (dvd_trans (Nat.pow_dvd_pow 2 (show 2 ≤ k by unfold k;omega)) dvd) _
  · have ub : u ≤ K.factorial := eu.symm ▸ Nat.le_mul_of_pos_left u (by positivity : 0 < 2^e)
    calc
      _ ≤ 2^K * (2^K)^K := Nat.mul_le_mul (by rw [bk];exact Nat.lt_two_pow_self)
        (ub.trans ((Nat.factorial_le_pow K).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le K)))
      _ ≤ _ := by rw [← pow_mul,← pow_add];exact Nat.pow_le_pow_right (by decide) (by nlinarith)
  · intro j hj
    have no : ¬2^k ∣ n j := fun h => Nat.find_min ex (show n j < Nat.find ex by omega) ⟨⟨j,rfl⟩,h⟩
    obtain ⟨l,v,ov,ev⟩ := Nat.exists_eq_two_pow_mul_odd (pos j).ne'
    have lt : l < k := by
      by_contra! bad
      exact no (ev.symm ▸ dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 bad) v)
    have vu : v ∣ u := by
      have z := Nat.dvd_factorial (pos j) hj
      rw [eu,ev] at z
      exact ((Nat.coprime_two_left.mpr ov).symm.pow_right e).dvd_of_dvd_mul_left
        (dvd_trans (dvd_mul_left _ _) z)
    rw [ev,← mul_assoc,← pow_succ']
    exact Nat.mul_dvd_mul (dvd_trans (Nat.pow_dvd_pow 2 lt) dvd) vu
  · intro j
    have h : Odd (1+2*(j+1)) := ⟨j+1,by omega⟩
    obtain ⟨t,ht⟩ := ou.mul h
    exact ⟨i,t,by unfold center;rw [mul_assoc,ht,mul_comm]⟩

theorem isolationHighTwo (pos : ∀ i, 0 < n i) (mono : StrictMono n)
    (hd : Dyadic (Set.range n) D) (hi : HighTwo n) : WindowEstimate n (total n) := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 (directIso pos mono hd (by decide : 0 < 2))
  refine ⟨2,by decide,?_⟩
  intro K₀
  obtain ⟨K,b,Q,per,hit⟩ := recordPeriod pos hi (max k K₀)
  exact ⟨K,by omega,Q,per,1,by decide,hk K (by omega) Q per 1 (by decide) hit⟩

theorem irrationalHighTwo (pos : ∀ i, 0 < n i) (mono : StrictMono n)
    (hd : Dyadic (Set.range n) D) (hi : HighTwo n) : Irrational (total n) := by
  rintro ⟨q,hq⟩
  have nz : (q.den:ℤ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have p : Pair ((q.den:ℤ)*total n) ((q.den:ℤ)*total n) := by
    rw [← hq, Rat.cast_def]
    push_cast
    rw [mul_div_cancel₀ _ (by exact_mod_cast q.den_ne_zero)]
    exact Pair.int _
  exact incompatible n (total n) _ nz p (productEstimate pos mono hd _) (isolationHighTwo pos mono hd hi)
end
end Fib267.Appendix

/- Guard -/
open Real Finset Filter
namespace Fib267.Appendix
noncomputable section
variable {n : ℕ → ℕ} {D K Q M a L s C P : ℕ}
def primesTo (P : ℕ) := (range (P+1)).filter Nat.Prime
def stepMod (P : ℕ) := ∏ p ∈ primesTo P, p
lemma stepPos (P : ℕ) : 0 < stepMod P :=
  prod_pos fun _ h => (mem_filter.mp h).2.pos

def Guard (Q M a s C P : ℕ) : Prop :=
  ∀ b, 0 < b → ¬ b ∣ Q → ∀ d, s ≤ d+C → d ≤ s+C →
    ∀ j, b ∣ center Q M a j+d →
    b.gcd (Q*M) = b.gcd Q ∧ P < b / (b.gcd Q)

lemma mkGuard (q : 0 < Q) (large : ∀ p ∈ primesTo P, p^(2*C+1) ∣ Q) (s : ℕ) :
    ∃ a < stepMod P, Guard Q (stepMod P) a s C P := by
  classical
  have prime {p} (h : p ∈ primesTo P) := (mem_filter.mp h).2
  choose! e u hu eq using fun p (hp : p ∈ primesTo P) =>
    Nat.exists_eq_pow_mul_and_not_dvd q.ne' p (prime hp).ne_one
  let Z := fun p => p^(e p)
  have dz (p) (hp : p ∈ primesTo P) : Z p ∣ Q := ⟨_,eq p hp⟩
  have maxz (p) (hp : p ∈ primesTo P) : ¬ Z p*p ∣ Q := by
    intro bad
    rw [eq p hp] at bad
    exact hu p hp (Nat.dvd_of_mul_dvd_mul_left (pow_pos (prime hp).pos _) bad)
  have big (p) (hp : p ∈ primesTo P) : 2*C < Z p := by
    have le : 2*C+1 ≤ e p := by
      by_contra! l
      apply maxz p hp
      unfold Z
      rw [← pow_succ]
      exact dvd_trans (Nat.pow_dvd_pow _ l) (large p hp)
    exact (Nat.lt_two_pow_self (n := 2*C)).trans_le
      ((Nat.pow_le_pow_left (prime hp).two_le _).trans (Nat.pow_le_pow_right (prime hp).pos (by omega)))
  obtain ⟨a,ha⟩ := simultaneousChoice Q s C (primesTo P) Z
    (fun _ h => (prime h).ne_zero) (fun _ h _ k ne => (Nat.coprime_primes (prime h) (prime k)).mpr ne)
    big dz maxz
  let M := stepMod P
  refine ⟨a%M,Nat.mod_lt _ (stepPos P),?_⟩
  intro b pb no d lo up j hit
  let g := b.gcd Q
  let r := b/g
  have pg : 0 < g := Nat.gcd_pos_of_pos_left Q pb
  have gb : g ∣ b := Nat.gcd_dvd_left _ _
  have gq : g ∣ Q := Nat.gcd_dvd_right _ _
  have cop : r.Coprime (Q/g) := Nat.coprime_div_gcd_div_gcd pg
  have cr (p) (hp : p ∈ primesTo P) : ¬ p ∣ r := by
    intro pr
    have z : Z p ∣ g := by
      have zz := dz p hp
      have cp := (cop.of_dvd_left pr).pow_left (e p)
      exact cp.dvd_of_dvd_mul_right (by rwa [Nat.mul_div_cancel' gq])
    have mod : a%M + M*(j+1) ≡ a [MOD M] := by
      simpa using (Nat.mod_modEq a M).add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right M (j+1)))
    exact ha _ mod p hp d lo up (dvd_trans (Nat.mul_dvd_mul_right z p)
      (dvd_trans ((Nat.dvd_div_iff_mul_dvd gb).mp pr) hit))
  have rc : r.Coprime M := Nat.coprime_prod_right_iff.mpr fun p hp =>
    ((prime hp).coprime_iff_not_dvd.mpr (cr p hp)).symm
  constructor
  · have gcd : (g*r).gcd (g*(Q/g*M)) = g := by
      rw [Nat.gcd_mul_left,(Nat.coprime_mul_iff_right.mpr ⟨cop,rc⟩).gcd_eq_one,mul_one]
    rw [show g*r = b from Nat.mul_div_cancel' gb,← mul_assoc,Nat.mul_div_cancel' gq] at gcd
    exact gcd
  · have ne : r ≠ 1 := by
      intro h
      have t : g*r = b := Nat.mul_div_cancel' gb
      rw [h,mul_one] at t
      exact no (t ▸ gq)
    obtain ⟨p,pp,pr⟩ := Nat.exists_prime_and_dvd ne
    have pl : P < p := by
      by_contra! bad
      exact cr p (mem_filter.mpr ⟨mem_range.mpr (by omega),pp⟩) pr
    exact pl.trans_le (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd pb gb) pg) pr)
end
end Fib267.Appendix

/- Live -/
open Real Finset Filter
namespace Fib267.Appendix
noncomputable section
open Classical
variable {n : ℕ → ℕ} {D K Q M a L s C P : ℕ} {A : Set ℕ}

def live (A : Set ℕ) (h : ℕ) := (range (h+1)).filter fun b => b ∈ A ∧ atom b h ≠ 0
def valA (A : Set ℕ) (h : ℕ) := ∑ b ∈ live A h, (atom b h:ℝ)
def cnt (A : Set ℕ) (h : ℕ) := ((live A h).card:ℝ)
lemma cntPos (A : Set ℕ) (h) : 0 ≤ cnt A h := Nat.cast_nonneg _
lemma liveMem {h b} (e : b ∈ live A h) : b ≤ h ∧ b ∈ A ∧ atom b h ≠ 0 := by
  simpa [live] using e
lemma valBound (ap : ∀ b ∈ A, 0 < b) (h) : |valA A h| ≤ cnt A h := by
  apply (abs_sum_le_sum_abs _ _).trans
  have e (b) (hb : b ∈ live A h) := (atom_info (ap _ (liveMem hb).2.1) (liveMem hb).2.2).2.2
  rw [sum_congr rfl e];simp [cnt]
lemma emptyLive (min : ∀ b ∈ A, s ≤ b) {h} (l : h < s) : live A h = ∅ := by
  apply eq_empty_of_forall_notMem
  intro b hb
  exact l.not_ge ((min b (liveMem hb).2.1).trans (liveMem hb).1)

lemma valRange (ap : ∀ b ∈ A, 0 < b) {h : ℕ} (F : Finset ℕ) (ok : ∀ b ∈ F, b ∈ A)
    (cover : ∀ b ∈ A, b ≤ h → b ∈ F) :
    valA A h = ∑ b ∈ F, (atom b h : ℝ) := by
  apply sum_subset
  · intro b hb
    exact cover b (liveMem hb).2.1 (liveMem hb).1
  intro b hb no
  have e : atom b h = 0 := by
    by_contra ne
    exact no (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (atom_info (ap b (ok b hb)) ne).1),ok b hb,ne⟩)
  simp [e]

lemma cancelLive (pos : ∀ i, 0 < n i) (mono : StrictMono n)
    {N : ℕ} (qN : Q ∣ N) (four : 4 ∣ N)
    (aiff : ∀ b, b ∈ A ↔ b ∈ Set.range n ∧ ¬ 2*b ∣ Q) (h : ℕ) :
    (coeff n (N+h):ℝ) - coeff n h = valA A (N+h) - valA A h := by
  let F := (range (N+h+1)).image n
  let G := F.filter (fun b => ¬ 2*b ∣ Q)
  have mem {b} (hb : b ∈ F) : b ∈ Set.range n := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    exact ⟨i,rfl⟩
  have ap (b) (hb : b ∈ A) : 0 < b := by
    obtain ⟨i,rfl⟩ := ((aiff b).mp hb).1
    exact pos i
  have ok (b) (hb : b ∈ G) := (aiff b).mpr ⟨mem (mem_filter.mp hb).1,(mem_filter.mp hb).2⟩
  have cover (b) (hb : b ∈ A) (le : b ≤ N+h) : b ∈ G := by
    obtain ⟨⟨i,rfl⟩,ne⟩ := (aiff b).mp hb
    exact mem_filter.mpr ⟨mem_image.mpr ⟨i,mem_range.mpr (Nat.lt_succ_of_le ((mono.id_le i).trans le)),rfl⟩,ne⟩
  rw [valRange ap G ok cover,valRange ap G ok (fun b hb e => cover b hb (by omega)),
    coeff_expand pos mono (le_refl (N+h)),coeff_expand pos mono (show h ≤ N+h by omega),
    ← sum_sub_distrib,← sum_sub_distrib]
  symm
  apply Eq.trans (b := ∑ b ∈ F, ((atom b (N+h):ℝ) - atom b h))
  · apply sum_subset (filter_subset _ _)
    intro b hb no
    obtain ⟨i,rfl⟩ := mem hb
    have dv : 2*n i ∣ Q := by by_contra bad; exact no (mem_filter.mpr ⟨hb,bad⟩)
    rw [atom_shift (pos i) (dvd_trans dv qN) four,sub_self]
  unfold F
  rw [sum_image mono.injective.injOn]

lemma cntBound (min : ∀ b ∈ A, s ≤ b) (d : ℕ) : cnt A (s+d) ≤ (d:ℝ)+1 := by
  have e : live A (s+d) ⊆ Icc s (s+d) := fun b hb =>
    mem_Icc.mpr ⟨min b (liveMem hb).2.1,(liveMem hb).1⟩
  have hh := card_le_card e
  rw [Nat.card_Icc] at hh
  unfold cnt
  exact_mod_cast (show (live A (s+d)).card ≤ d+1 by omega)

def wgt (d : ℕ) := ((d:ℝ)+1)*x^d
lemma wgtSum : Summable wgt := by
  have h := summable_pow_mul_geometric_of_norm_lt_one 1 (r := x)
    (by rw [Real.norm_eq_abs,abs_of_pos xpos];exact xlt)
  unfold wgt; simpa only [pow_one,add_mul,one_mul] using h.add (summable_geometric_of_lt_one xpos.le xlt)
lemma wgtPos (d) : 0 ≤ wgt d := mul_nonneg (by positivity) (pow_nonneg xpos.le _)
lemma smallTail (ε : ℝ) (pe : 0 < ε) : ∀ᶠ k in atTop, (∑' d, wgt (d+k)) < ε := by
  have t := wgtSum.hasSum.tendsto_sum_nat
  filter_upwards [t.eventually (lt_mem_nhds (show (∑' i, wgt i)-ε < ∑' i, wgt i by linarith))] with k hk
  change (∑' i, wgt i)-ε < ∑ i ∈ range k, wgt i at hk
  linarith only [hk,wgtSum.sum_add_tsum_nat_add k]
end
end Fib267.Appendix

/- InitVal -/
open Real Finset Filter
namespace Fib267.Appendix
noncomputable section
open Classical
variable {n : ℕ → ℕ} {D K Q M a L s C P : ℕ} {A : Set ℕ}
lemma seriesBound {f g : ℕ → ℝ} (hg : Summable g) (e : ∀ d, |f d| ≤ g d) :
    Summable f ∧ |∑' d, f d| ≤ ∑' d, g d := by
  have h := Summable.of_nonneg_of_le (fun d => abs_nonneg (f d)) e hg
  have hn : Summable (fun d => ‖f d‖) := by simpa only [Real.norm_eq_abs] using h
  exact ⟨hn.of_norm,by simpa only [Real.norm_eq_abs] using
    (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum (by simpa only [Real.norm_eq_abs] using e) hg)⟩

def seqA (A : Set ℕ) (N d : ℕ) := valA A (N+(d+1))*x^(d+1)
lemma initVal (sp : 0 < s) (min : ∀ b ∈ A, s ≤ b) (sa : s ∈ A)
    (tail : (∑' d, wgt (d+s)) < 1/2) :
    ∃ v, HasSum (seqA A 0) v ∧ FirstCase s s v 0 := by
  have ap (b) (hb : b ∈ A) := sp.trans_le (min b hb)
  let f := fun d => valA A (s+d)*x^d
  have dom (d) : |f d| ≤ wgt d := by
    unfold f wgt
    rw [abs_mul,abs_of_pos (pow_pos xpos d)]
    exact mul_le_mul_of_nonneg_right ((valBound ap _).trans (cntBound min d)) (pow_nonneg xpos.le _)
  have sf := (seriesBound wgtSum dom).1
  have tl := (seriesBound ((summable_nat_add_iff s).mpr wgtSum)
    (f := fun d => f (d+s)) (fun d => dom (d+s))).2.trans_lt tail
  have first (d) (hd : d ∈ range s) : 0 ≤ f d ∧ f d ≤ x^d := by
    have h := mem_range.mp hd
    have incl : live A (s+d) ⊆ {s+d} := by
      intro b hb
      obtain ⟨_,ab,bz⟩ := liveMem hb
      obtain ⟨j,eq⟩ := of_not_not (fun u => bz (atom_miss u) : ¬¬ OddHit b (s+d))
      have l := min b ab
      have z : j = 0 := by
        by_contra! bad
        have := Nat.mul_le_mul (show 2 ≤ 2*j+1 by omega) l
        omega
      simp [z] at eq
      exact mem_singleton.mpr eq.symm
    by_cases hh : s+d ∈ live A (s+d)
    · have e := Subset.antisymm incl (singleton_subset_iff.mpr hh)
      have eq : atom (s+d) (s+d) = 1 := by simpa using atom_hit (show 0 < s+d by omega) 0
      simp [f,valA,e,eq,(pow_pos xpos d).le]
    have e : live A (s+d) = ∅ := eq_empty_of_forall_notMem fun i hi =>
      hh ((mem_singleton.mp (incl hi)) ▸ hi)
    simp [f,valA,e,(pow_pos xpos d).le]
  have one : f 0 = 1 := by
    have e : atom s s = 1 := by simpa using atom_hit sp 0
    have z : live A s = {s} := by
      ext b
      constructor
      · intro hb
        exact mem_singleton.mpr ((liveMem hb).1.antisymm (min _ (liveMem hb).2.1))
      intro hb; rw [mem_singleton.mp hb];simp [live,sa,e]
    simp [f,valA,z,e]
  have low : 1 ≤ ∑ d ∈ range s, f d := one ▸ single_le_sum (f := f) (fun d hd => (first d hd).1) (mem_range.mpr sp)
  have high : ∑ d ∈ range s, f d ≤ 3 := by
    apply (sum_le_sum (fun d hd => (first d hd).2)).trans
    apply ((summable_geometric_of_lt_one xpos.le xlt).sum_le_tsum (range s)
      (fun i _ => pow_nonneg xpos.le i)).trans
    rw [tsum_geometric_of_lt_one xpos.le xlt,inv_le_iff_one_le_mul₀ (sub_pos.mpr xlt)]
    nlinarith [geoIdentity,xpos]
  refine ⟨x^s*(∑' d, f d),?_,Or.inl ⟨rfl,rfl,?_,?_⟩⟩
  · have eq : (∑ d ∈ range (s-1), seqA A 0 d) = 0 := by
      apply sum_eq_zero
      intro d hd
      have := mem_range.mp hd
      simp [seqA,valA,emptyLive min (show d+1 < s by omega)]
    rw [← add_zero (x^s * _),← eq,← hasSum_nat_add_iff]
    convert sf.hasSum.mul_left (x^s) using 1
    funext d
    unfold seqA f
    rw [zero_add,show d+(s-1)+1=s+d by omega,pow_add]
    ring
  · rw [abs_lt] at tl
    have h : 1/4 < ∑' i, f i := by linarith only [low,tl.1,sf.sum_add_tsum_nat_add s]
    linarith only [mul_lt_mul_of_pos_left h (pow_pos xpos s)]
  · rw [abs_lt] at tl
    rw [abs_mul,abs_of_pos (pow_pos xpos s),mul_comm (4:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg xpos.le _)
    rw [abs_le];constructor <;> linarith only [low,high,tl.1,tl.2,sf.sum_add_tsum_nat_add s]
end
end Fib267.Appendix

/- Inc -/
open Real Finset Filter
namespace Fib267.Appendix
noncomputable section
open Classical
variable {n : ℕ → ℕ} {D K Q M a L s C P : ℕ} {A : Set ℕ}
def hcount (Q M a L b d : ℕ) := (hitsAt b (fun j => center Q M a j+d) L).card
def incid (Q M a L : ℕ) (I : Finset ℕ) (b : ℕ) := ∑ d ∈ I, hcount Q M a L b d
def freq (A : Set ℕ) (Q M a : ℕ) (I : Finset ℕ) (j : ℕ) :=
  ∑ d ∈ I, cnt A (center Q M a j+d)
lemma freqPos (A Q M a I j) : 0 ≤ freq A Q M a I j := sum_nonneg fun _ _ => cntPos _ _
lemma freqEq (ap : ∀ b ∈ A, 0 < b) (I : Finset ℕ) (Q M a L : ℕ) :
    ∃ F : Finset ℕ, (∀ b ∈ F, b ∈ A) ∧
    ∑ j ∈ range L, freq A Q M a I j = ∑ b ∈ F, (incid Q M a L I b:ℝ) := by
  let H := fun j d => center Q M a j+d
  let F := (range L).biUnion fun j => I.biUnion fun d => live A (H j d)
  have ok (b) (hb : b ∈ F) : b ∈ A := by
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hb
    obtain ⟨d,_,hd⟩ := mem_biUnion.mp hj
    exact (liveMem hd).2.1
  refine ⟨F,ok,?_⟩
  have e (j) (hj : j ∈ range L) (d) (hd : d ∈ I) :
      cnt A (H j d) = ∑ b ∈ F, |(atom b (H j d):ℝ)| := by
    have eq : live A (H j d) ⊆ F := fun b hb => mem_biUnion.mpr ⟨j,hj,mem_biUnion.mpr ⟨d,hd,hb⟩⟩
    rw [← sum_subset eq (by
      intro b hb no
      have z : atom b (H j d) = 0 := by
        by_contra bad
        exact no (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (atom_info (ap b (ok b hb)) bad).1),ok b hb,bad⟩)
      simp [z])]
    rw [sum_congr rfl (fun b hb => (atom_info (ap _ (liveMem hb).2.1) (liveMem hb).2.2).2.2)]
    simp [cnt]
  unfold freq
  rw [sum_congr rfl (fun j hj => sum_congr rfl (e j hj)),sum_comm]
  unfold incid
  simp only [Nat.cast_sum]
  rw [sum_comm (s := F)]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  exact sum_congr rfl fun b hb => atomCount b (ap b (ok b hb)) _ _

lemma oneFreq {b d : ℕ} (pb : 0 < b) (q : 0 < Q) (m : 0 < M) (aa : a < M) (l : 0 < L)
    (hit : hcount Q M a L b d ≠ 0) :
    b.gcd Q ∣ d ∧ hcount Q M a L b d ≤ 2*M*L/(b/(b.gcd Q))+1 ∧
    hcount Q M a L b d ≤ L/(b/(b.gcd (Q*M)))+1 := by
  let F := hitsAt b (fun j => center Q M a j+d) L
  have h (j) (hj : j ∈ F) := (atom_info (h := center Q M a j+d) pb (mem_filter.mp hj).2).2.1
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_ne_zero hit : 0 < F.card)
  let f := fun j => a + M*(j+1)
  have fi : Function.Injective f :=
    fun i j e => (centerMono q m a).injective (congrArg (fun z => Q*z) e)
  have z := countPlus Q b d (2*M*L) pb (F.image f)
    (by intro x hx; obtain ⟨j,hj,rfl⟩ := mem_image.mp hx; exact centerBound m aa l (mem_range.mp (mem_filter.mp hj).1))
    (by intro x hx; obtain ⟨j,hj,rfl⟩ := mem_image.mp hx; exact h j hj)
  rw [card_image_of_injective _ fi] at z
  refine ⟨(Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right b Q)
    (a+M*(i+1)))).mpr (dvd_trans (Nat.gcd_dvd_left _ _) (h i hi)),z,?_⟩
  apply countPlus (Q*M) b (Q*(a+M)+d) L pb F
  · exact fun j hj => (mem_range.mp (mem_filter.mp hj).1).le
  intro j hj
  rw [show Q*M*j+(Q*(a+M)+d) = center Q M a j+d by unfold center;ring]
  exact h j hj

lemma totalInc {b : ℕ} (pb : 0 < b) (q : 0 < Q) (m : 0 < M) (aa : a < M) (l : 0 < L)
    (I : Finset ℕ) (s : ℕ) (hi : ∀ d ∈ I, 0 < d ∧ d ≤ 2*s) :
    incid Q M a L I b*b ≤ 2*M*L*(2*s) + 2*s*b := by
  unfold incid
  rw [← sum_filter_of_ne (p := fun d => hcount Q M a L b d ≠ 0) (fun _ _ h => h)]
  exact pairsAtIndex b _ _ _ (Nat.gcd_pos_of_pos_left Q pb) (Nat.gcd_dvd_left _ _) _
    (fun d hd => ⟨(hi d (mem_filter.mp hd).1).1,(hi d (mem_filter.mp hd).1).2,
      (oneFreq pb q m aa l (mem_filter.mp hd).2).1⟩) _
    (fun d hd => (oneFreq pb q m aa l (mem_filter.mp hd).2).2.1)
end
end Fib267.Appendix

/- Near -/
open Real Finset Filter
namespace Fib267.Appendix
noncomputable section
open Classical
variable {n : ℕ → ℕ} {D K Q M a L s C P : ℕ} {A : Set ℕ}
def band (s C : ℕ) := Icc (s-C) (s+C)
lemma bandInc {b : ℕ} (pb : 0 < b) (bl : b ≤ L) (no : ¬b ∣ Q)
    (q : 0 < Q) (m : 0 < M) (aa : a < M) (l : 0 < L)
    (guarded : Guard Q M a s C P) (cs : (2*C+1)^2 ≤ s) (pl : P ≤ L) (_pp : 0 < P) :
    incid Q M a L (band s C) b*b ≤ L*(3*s) ∧
    (b < P*s → incid Q M a L (band s C) b*b ≤ L*(2*C+1)^2 ∨
       incid Q M a L (band s C) b*P ≤ 2*L) := by
  let H := hcount Q M a L b
  let I := (band s C).filter fun d => H d ≠ 0
  have eq : incid Q M a L (band s C) b = ∑ d ∈ I, H d :=
    (sum_filter_of_ne (fun _ _ h => h)).symm
  rw [eq]
  let g := b.gcd Q
  have gb : g ∣ b := Nat.gcd_dvd_left _ _
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ pb
  have bounds (d) (hd : d ∈ I) : s ≤ d+C ∧ d ≤ s+C := by
    have hh := mem_Icc.mp (mem_filter.mp hd).1
    omega
  have data (d) (hd : d ∈ I) : g ∣ d ∧ H d*b ≤ L*g+b ∧ H d*P ≤ 2*L := by
    have nz := (mem_filter.mp hd).2
    have z := oneFreq pb q m aa l nz
    obtain ⟨j,hj⟩ := card_pos.mp (Nat.pos_of_ne_zero nz :
      0 < (hitsAt b (fun j => center Q M a j+d) L).card)
    obtain ⟨ge,le⟩ := guarded b pb no d (bounds d hd).1 (bounds d hd).2 j
      (atom_info pb (mem_filter.mp hj).2).2.1
    have hh : H d ≤ L/(b/g)+1 := by rw [← show b.gcd (Q*M) = g from ge]; exact z.2.2
    refine ⟨z.1,?_,?_⟩
    · apply (Nat.mul_le_mul_right b hh).trans
      rw [add_mul,one_mul]
      exact Nat.add_le_add_right (by
        calc
          _ = L/(b/g)*(b/g)*g := by rw [mul_assoc,Nat.div_mul_cancel gb]
          _ ≤ _ := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)) _
    · apply (Nat.mul_le_mul_right P hh).trans
      rw [add_mul,one_mul,two_mul]
      exact Nat.add_le_add ((Nat.mul_le_mul_left _ le.le).trans (Nat.div_mul_le_self _ _)) pl
  by_cases small : g ≤ 2*C
  · have cc : I.card ≤ 2*C+1 := by
      apply (card_le_card (filter_subset _ (band s C))).trans
      unfold band
      rw [Nat.card_Icc];omega
    have e : (∑ d ∈ I, H d)*b ≤ L*(2*C+1)^2 := by
      rw [sum_mul]
      have h := sum_le_card_nsmul I (fun d => H d*b) (L*(2*C+1)) (by
        intro d hd
        apply (data d hd).2.1.trans
        rw [mul_add,mul_one]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ small) bl)
      rw [smul_eq_mul] at h
      apply h.trans
      exact (Nat.mul_le_mul_right _ cc).trans (by ring_nf;exact le_rfl)
    exact ⟨e.trans (Nat.mul_le_mul_left _ (by omega)),fun _ => Or.inl e⟩
  by_cases emp : I.Nonempty
  · obtain ⟨d,hd⟩ := emp
    have e : I = {d} := by
      ext i
      exact ⟨fun h => mem_singleton.mpr (offsetUnique s C g i d (by omega) (bounds i h) (bounds d hd)
        (data i h).1 (data d hd).1),fun h => (mem_singleton.mp h).symm ▸ hd⟩
    rw [e,sum_singleton]
    have ds := bounds d hd
    have dg := Nat.le_of_dvd (show 0 < d by nlinarith [ds.1]) (data d hd).1
    refine ⟨(data d hd).2.1.trans ?_,fun _ => Or.inr (data d hd).2.2⟩
    have r : g+1 ≤ 3*s := by nlinarith [ds.2]
    exact (Nat.add_le_add_left bl _).trans (by rw [← Nat.mul_succ];exact Nat.mul_le_mul_left _ r)
  simp [not_nonempty_iff_eq_empty.mp emp]
end
end Fib267.Appendix

/- Mass -/
open Real Finset Filter
namespace Fib267.Appendix
noncomputable section
open Classical
variable {n : ℕ → ℕ} {D K Q M a L s C P : ℕ} {A : Set ℕ}
lemma massSet (hd : Dyadic A D) (s : ℕ) (hs : 0 < s)
    (F : Finset ℕ) (hf : ∀ b ∈ F, b ∈ A ∧ s ≤ b)
    (f : ℕ → ℝ) (B : ℝ) (hb : 0 ≤ B)
    (bnd : ∀ b ∈ F, f b * b ≤ B) :
    ∑ b ∈ F, f b ≤ B*(2*D/s) := by
  let k := F.sup id
  have h (b) (h : b ∈ F) : b < 2^k*s :=
    ((show b ≤ k from le_sup (f := id) h).trans_lt Nat.lt_two_pow_self).trans_le
      (Nat.le_mul_of_pos_right _ hs)
  have e := (dyadicFinite hd k s hs F (fun b h' =>
    ⟨(hf b h').1,(hf b h').2,h b h'⟩)).2
  apply le_trans _ (mul_le_mul_of_nonneg_left e hb)
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro b h'
  have pb : (0:ℝ) < b := by exact_mod_cast hs.trans_le (hf b h').2
  rw [mul_one_div]
  exact (le_div_iff₀ pb).mpr (bnd b h')

lemma aggregate (hd : Dyadic A D) (sp : 0 < s) (min : ∀ b ∈ A, s ≤ b)
    (q : 0 < Q) (m : 0 < M) (aa : a < M)
    (I : Finset ℕ) (hi : ∀ d ∈ I, 0 < d ∧ d ≤ 2*s)
    (B : ℝ) (low : ∀ L : ℕ, s ≤ L → ∀ F : Finset ℕ, (∀ b ∈ F, b ∈ A ∧ b ≤ L) →
      (∑ b ∈ F, (incid Q M a L I b:ℝ)) ≤ L*B) :
    ∀ᶠ L in atTop, ∑ j ∈ range L, freq A Q M a I j ≤ L*(B+1/128) := by
  let V := I.card*(Q*(2*M)+2)
  filter_upwards [eventually_ge_atTop s,eventually_ge_atTop (128*V*(2*D))] with L sl ll
  have l := sp.trans_le sl
  obtain ⟨F,ok,e⟩ := freqEq (fun b hb => sp.trans_le (min b hb)) I Q M a L
  rw [e,← sum_filter_add_sum_filter_not F (fun b => b ≤ L),mul_add]
  apply add_le_add (low L sl _ (fun b hb => ⟨ok _ (mem_filter.mp hb).1,(mem_filter.mp hb).2⟩))
  have h := massSet hd L l (F.filter fun b => ¬b ≤ L)
    (fun b hb => ⟨ok _ (mem_filter.mp hb).1,by have := (mem_filter.mp hb).2;omega⟩)
    (fun b => (incid Q M a L I b:ℝ)) ((V:ℝ)*L) (by positivity) (by
      intro b hb
      have pb := sp.trans_le (min _ (ok _ (mem_filter.mp hb).1))
      have c : incid Q M a L I b*b ≤ V*L := by
        unfold incid V
        rw [sum_mul,mul_assoc I.card]
        apply (sum_le_card_nsmul I _ ((Q*(2*M)+2)*L) ?_).trans (by rw [smul_eq_mul])
        intro d hd
        obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hi d hd).1.ne'
        apply (futureCounts q m aa l d b pb).1.trans
        rw [add_mul,mul_assoc Q]
        have := (hi (d+1) hd).2
        omega
      exact_mod_cast c)
  apply h.trans
  have le : 128*(V:ℝ)*(2*D) ≤ L := by exact_mod_cast ll
  rw [show (V:ℝ)*L*(2*D/L) = V*(2*D) by field_simp]
  linarith

def budget (D M : ℕ) : ℝ := (4*(M:ℝ)+2)*(2*D)+1
lemma budgetPos (D M) : 0 < budget D M := by unfold budget;positivity

lemma frontMass (hd : Dyadic A D) (sp : 0 < s) (min : ∀ b ∈ A, s ≤ b)
    (q : 0 < Q) (m : 0 < M) (aa : a < M) :
    ∀ᶠ L in atTop, ∑ j ∈ range L, freq A Q M a (Icc 1 (2*s)) j ≤ L*budget D M := by
  have z := aggregate hd sp min q m aa (Icc 1 (2*s)) (fun _ h => mem_Icc.mp h)
    ((4*(M:ℝ)+2)*(2*D)) (by
      intro L sl F ok
      have h := massSet hd s sp F (fun b hb => ⟨(ok b hb).1,min _ (ok b hb).1⟩)
        (fun b => (incid Q M a L (Icc 1 (2*s)) b:ℝ)) ((4*(M:ℝ)+2)*L*s) (by positivity) (by
          intro b hb
          have pb := sp.trans_le (min _ (ok b hb).1)
          have hp := totalInc pb q m aa (sp.trans_le sl) (Icc 1 (2*s)) s (fun _ h => mem_Icc.mp h)
          have bnd : incid Q M a L (Icc 1 (2*s)) b*b ≤ (4*M+2)*L*s := by
            apply hp.trans
            nlinarith only [Nat.mul_le_mul_left (2*s) (ok b hb).2]
          exact_mod_cast bnd)
      apply h.trans
      exact le_of_eq (by field_simp))
  filter_upwards [z] with L hl
  exact hl.trans (mul_le_mul_of_nonneg_left (by unfold budget;linarith) (Nat.cast_nonneg _))
end
end Fib267.Appendix

/- Rare -/
open Real Finset Filter
namespace Fib267.Appendix
noncomputable section
open Classical
variable {n : ℕ → ℕ} {D K Q M a L s C P : ℕ} {A : Set ℕ}
lemma nearMass {p : ℕ} (ep : P = 2^p)
    (hd : Dyadic A D) (sp : 0 < s) (min : ∀ b ∈ A, s ≤ b)
    (q : 0 < Q) (m : 0 < M) (aa : a < M)
    (no : ∀ b ∈ A, ¬ b ∣ Q) (guarded : Guard Q M a s C P)
    (big : (2*C+1)^2 ≤ s) (ps : P ≤ s)
    (tiny : ((2*C+1:ℝ)^2)*(2*D/s) + (D*p*2+6*D:ℝ)/P ≤ 1/128) :
    ∀ᶠ L in atTop, ∑ j ∈ range L, freq A Q M a (band s C) j ≤ L*(1/64:ℝ) := by
  have pp : 0 < P := by rw [ep];positivity
  have z := aggregate hd sp min q m aa (band s C) (by
    intro d hd
    obtain ⟨h1,h2⟩ := mem_Icc.mp hd
    have : C < s := by nlinarith
    omega) (1/128) (by
      intro L sl F ok
      let f := fun b => (incid Q M a L (band s C) b:ℝ)
      have data (b) (hb : b ∈ F) := bandInc (sp.trans_le (min _ (ok b hb).1))
        (ok b hb).2 (no _ (ok b hb).1) q m aa (sp.trans_le sl) guarded big (ps.trans sl) pp
      let G := F.filter fun b => b < P*s
      have ds := dyadicFinite hd p s sp G (by
        intro b hb
        obtain ⟨bf,bl⟩ := mem_filter.mp hb
        exact ⟨(ok b bf).1,min _ (ok b bf).1,by rwa [← ep]⟩)
      let B := (L:ℝ)*(2*C+1)^2
      have sm : ∑ b ∈ G, f b ≤ B*(2*D/s)+(D:ℝ)*p*(2*L/P) := by
        apply (sum_le_sum (s := G) (f := f) (g := fun b => B*(1/(b:ℝ))+2*L/P) (by
          intro b hb
          obtain ⟨bf,bl⟩ := mem_filter.mp hb
          have pb := sp.trans_le (min _ (ok b bf).1)
          rcases (data b bf).2 bl with h|h
          · apply le_add_of_le_of_nonneg _ (by positivity)
            rw [mul_one_div,le_div_iff₀ (by positivity)]
            unfold B f;exact_mod_cast h
          · apply le_add_of_nonneg_of_le (by unfold B;positivity)
            rw [le_div_iff₀ (by positivity)]
            unfold f;exact_mod_cast h)).trans
        rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left ds.2 (by unfold B;positivity))
          (mul_le_mul_of_nonneg_right (by exact_mod_cast ds.1) (by positivity))
      have lg := massSet hd (P*s) (by positivity) (F.filter (fun b => ¬ b < P*s))
        (fun b hb => ⟨(ok b (mem_filter.mp hb).1).1,le_of_not_gt (mem_filter.mp hb).2⟩)
        f ((L:ℝ)*(3*s)) (by positivity) (by intro b hb;unfold f; exact_mod_cast (data b (mem_filter.mp hb).1).1)
      rw [← sum_filter_add_sum_filter_not F (fun b => b < P*s)]
      apply (add_le_add sm lg).trans
      apply le_trans _ (mul_le_mul_of_nonneg_left tiny (Nat.cast_nonneg L))
      unfold B
      exact le_of_eq (by push_cast; field_simp;ring))
  filter_upwards [z] with L h
  convert h using 2
  ring
end
end Fib267.Appendix

/- Far -/
open Real Finset Filter
namespace Fib267.Appendix
noncomputable section
open Classical
variable {n : ℕ → ℕ} {D K Q M a L s C P : ℕ} {A : Set ℕ}
lemma singleMass (hd : Dyadic A D) (sp : 0 < s) (min : ∀ b ∈ A, s ≤ b)
    (q : 0 < Q) (m : 0 < M) (aa : a < M) (long : s*Q ≤ L) (d : ℕ) :
    ∑ j ∈ range L, cnt A (center Q M a j+(d+1)) ≤ L*gain D M/s*((d:ℝ)+1) := by
  have l := (Nat.mul_pos sp q).trans_le long
  have ap (b) (hb : b ∈ A) := sp.trans_le (min b hb)
  obtain ⟨F,ok,e⟩ := freqEq ap {d+1} Q M a L
  simp only [freq,incid,sum_singleton] at e
  rw [e,← sum_filter_add_sum_filter_not F (fun b => b ≤ L)]
  let B := (L:ℝ)*(2*M+3)*((d:ℝ)+1)
  let f := fun b => (hcount Q M a L b (d+1):ℝ)
  have sm := massSet hd s sp (F.filter fun b => b ≤ L)
    (fun b hb => ⟨ok _ (mem_filter.mp hb).1,min b (ok _ (mem_filter.mp hb).1)⟩)
    f B (by unfold B;positivity) (by
      intro b hb
      obtain ⟨bf,bl⟩ := mem_filter.mp hb
      have c : f b*b ≤ (2*M*(L:ℝ))*(d+1)+b := by
        unfold f hcount;exact_mod_cast (futureCounts q m aa l d b (ap _ (ok b bf))).2
      unfold B
      have bb : (b:ℝ) ≤ L := by exact_mod_cast bl
      linarith [show 0 ≤ (L:ℝ)*d by positivity,Nat.cast_nonneg (α := ℝ) L])
  have lg := massSet hd L l (F.filter fun b => ¬ b ≤ L)
    (fun b hb => ⟨ok _ (mem_filter.mp hb).1,by have := (mem_filter.mp hb).2;omega⟩)
    f (Q*B) (by unfold B;positivity) (by
      intro b hb
      have c : f b*b ≤ (Q:ℝ)*(2*M*(L:ℝ))+(d+1) := by
        unfold f hcount;exact_mod_cast (futureCounts q m aa l d b (ap _ (ok b (mem_filter.mp hb).1))).1
      have lq : (1:ℝ) ≤ (Q:ℝ)*L := by exact_mod_cast Nat.mul_pos q l
      unfold B
      linarith only [c,mul_le_mul_of_nonneg_right lq (show 0 ≤ (d:ℝ)+1 by positivity),
        show 0 ≤ (Q:ℝ)*L*M*d by positivity,show 0 ≤ (Q:ℝ)*L*(d+1) by positivity])
  apply (add_le_add sm lg).trans
  have le : (s:ℝ)*Q ≤ L := by exact_mod_cast long
  have h3 : (Q:ℝ)*B*(2*D/L) ≤ B*(2*D/s) := by
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left le (show 0 ≤ B*D by unfold B;positivity)]
  apply (add_le_add le_rfl h3).trans
  unfold B gain
  exact le_of_eq (by ring)

def far (A : Set ℕ) (N s C i : ℕ) := cnt A (N+(s+(i+C+1)))*x^(i+C+1)
lemma farPos (A N s C i) : 0 ≤ far A N s C i := mul_nonneg (cntPos _ _) (pow_nonneg xpos.le _)
lemma farMass (hd : Dyadic A D) (sp : 0 < s) (min : ∀ b ∈ A, s ≤ b)
    (q : 0 < Q) (m : 0 < M) (aa : a < M) (long : s*Q ≤ L)
    (tiny : 2*gain D M*(∑' i, wgt (i+(C+1))) ≤ 1/6400) :
    (∀ j ∈ range L, Summable (far A (center Q M a j) s C)) ∧
    ∑ j ∈ range L, ∑' i, far A (center Q M a j) s C i ≤ L*(1/6400:ℝ) := by
  have h := matrixBound (range L) (fun j => far A (center Q M a j) s C)
    (fun _ => farPos _ _ _ _) ((L:ℝ)*(2*gain D M)) (fun i => wgt (i+(C+1)))
    ((summable_nat_add_iff _).mpr wgtSum) (by
      intro i
      unfold far wgt
      rw [← sum_mul,← mul_assoc,← Nat.add_assoc i C 1,← Nat.add_assoc s (i+C) 1]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg xpos.le _)
      apply (singleMass hd sp min q m aa long (s+(i+C))).trans
      push_cast
      have one : (1:ℝ) ≤ s := by exact_mod_cast sp
      have h1 : (s:ℝ)+(i+C)+1 ≤ s*(2*((i:ℝ)+C+1+1)) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) i,Nat.cast_nonneg (α := ℝ) C]
      apply (mul_le_mul_of_nonneg_left h1 (show 0 ≤ (L:ℝ)*gain D M/s by unfold gain;positivity)).trans
      exact le_of_eq (by field_simp))
  exact ⟨h.1,h.2.trans (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left tiny (Nat.cast_nonneg _))⟩
end
end Fib267.Appendix

/- MakeWin -/
open scoped goldenRatio
open Real Finset Filter
namespace Fib267.Appendix
noncomputable section
open Classical
variable {n : ℕ → ℕ} {D K Q M a L s C P : ℕ} {A : Set ℕ}
lemma makeWindow (pos : ∀ i, 0 < n i) (mono : StrictMono n)
    (aiff : ∀ b, b ∈ A ↔ b ∈ Set.range n ∧ ¬ 2*b ∣ Q)
    (sp : 0 < s) (min : ∀ b ∈ A, s ≤ b) (sa : s ∈ A)
    (tl : (∑' d, wgt (d+s)) < 1/2) (big : x^s < 1/8)
    (cs : C < s) (N : ℕ) (qN : Q ∣ N) (four : 4 ∣ N)
    (few : 100*(∑ d ∈ Icc 1 (2*s), cnt A (N+d)) < φ^C)
    (gap : (∑ d ∈ band s C, cnt A (N+d)) < 1)
    (sf : Summable (far A N s C)) (tiny : (∑' i, far A N s C i) ≤ 1/100) :
    Isolated n (total n) N := by
  obtain ⟨v,hv,fc⟩ := initVal sp min sa tl
  have eq : HasSum (seqA A N) (futureDiff n N / √5+v) := by
    convert (futureSeries pos mono N).add hv using 1
    funext d
    unfold seqA
    rw [cancelLive pos mono qN four aiff,zero_add];ring
  let T := range (s+C)
  let B := fun d => live A (N+(d+1))
  let F := T.sigma (α := fun _ => ℕ) B
  let enc := fun u : (Σ _ : ℕ, ℕ) => Nat.pair u.1 u.2
  have inj : Function.Injective enc := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    obtain ⟨rfl,rfl⟩ := Nat.pair_eq_pair.mp h
    rfl
  let H := F.image enc
  let dist := fun i => (Nat.unpair i).1+1
  let sign := fun i => atom (Nat.unpair i).2 (N+dist i)
  have mem {i} (hi : i ∈ H) : dist i ≤ s+C ∧ (Nat.unpair i).2 ∈ live A (N+dist i) := by
    obtain ⟨⟨d,b⟩,h,rfl⟩ := mem_image.mp hi
    obtain ⟨u,w⟩ := mem_sigma.mp h
    simpa only [dist,enc,Nat.unpair_pair] using (show d+1 ≤ s+C ∧ b ∈ live A (N+(d+1)) from ⟨mem_range.mp u,w⟩)
  have si (i) (hi : i ∈ H) : |(sign i:ℝ)| ≤ 1 := by
    have z := liveMem (mem hi).2
    exact (atom_info (sp.trans_le (min _ z.2.1)) z.2.2).2.2.le
  have di (i) (hi : i ∈ H) : dist i + C ≤ s := by
    by_contra! bad
    have g : dist i ∈ band s C := mem_Icc.mpr ⟨by omega,(mem hi).1⟩
    have u := single_le_sum (f := fun d => cnt A (N+d)) (fun _ _ => cntPos _ _) g
    have t := card_pos.mpr (show (live A (N+dist i)).Nonempty from ⟨_,(mem hi).2⟩)
    have : (1:ℝ) ≤ cnt A (N+dist i) := by unfold cnt;exact_mod_cast t
    exact gap.not_ge (this.trans u)
  have sz : 100*(H.card:ℝ) < φ^C := by
    apply lt_of_le_of_lt _ few
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    unfold H F
    rw [card_image_of_injective _ inj,card_sigma,Nat.cast_sum]
    have u : Icc 1 (2*s) = Ico 1 (2*s+1) := by ext; simp
    rw [u,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
    simp_rw [Nat.add_comm 1]
    exact sum_le_sum_of_subset_of_nonneg (f := fun d => cnt A (N+(d+1)))
      (range_mono (by omega : s+C ≤ 2*s)) (fun _ _ _ => cntPos _ _)
  have blockeq : block H dist sign x = ∑ d ∈ T, seqA A N d := by
    unfold block H F
    rw [sum_image inj.injOn,sum_sigma]
    apply sum_congr rfl
    intro d _
    simp only [seqA,valA,sum_mul,sign,dist,enc,Nat.unpair_pair,B]
  let y := ∑' i, seqA A N (i+(s+C))
  have yb : |y| ≤ x^s/100 := by
    have h := seriesBound (sf.mul_left (x^s)) (f := fun i => seqA A N (i+(s+C))) (by
      intro i
      unfold seqA far
      rw [abs_mul,abs_of_pos (pow_pos xpos _),show i+(s+C)+1=s+(i+C+1) by omega,pow_add]
      apply (mul_le_mul_of_nonneg_right (valBound (fun b hb => sp.trans_le (min b hb)) _)
        (by have := xpos;positivity)).trans
      exact le_of_eq (by ring))
    apply h.2.trans
    rw [tsum_mul_left]
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left tiny (pow_nonneg xpos.le s)
  have size0 : 100*((∅ : Finset ℕ).card:ℝ) < φ^C := by simp;exact pow_pos goldenRatio_pos _
  let W : Window s s C v 0 := ⟨H,∅,dist,sign,y,si,by simp,di,by simp,sz,size0,yb,fc,big⟩
  right
  refine ⟨s,s,C,v,0,W,?_⟩
  have sum := eq.summable.sum_add_tsum_nat_add (s+C)
  rw [eq.tsum_eq] at sum
  change (∑ d ∈ T, seqA A N d) + y = _ at sum
  have eqw : W.shifted = futureDiff n N / √5 + v := by
    change block H dist sign x + 0*x^s + (block ∅ dist sign x+y) = _
    rw [blockeq, show block ∅ dist sign x = 0 by simp [block],zero_mul,add_zero,zero_add,sum]
  rw [eqw,add_sub_cancel_right,mul_div_cancel₀ _ (by positivity)]
end
end Fib267.Appendix

/- Combine -/
open scoped goldenRatio
open Real Finset Filter
namespace Fib267.Appendix
noncomputable section
open Classical
variable {n : ℕ → ℕ} {D K Q M a L s C P : ℕ} {A : Set ℕ}
lemma threeCosts (L : ℕ) (l : 0 < L) (f g h : ℕ → ℝ) (B : ℝ) (bp : 0 < B)
    (pf : ∀ j, 0 ≤ f j) (pg : ∀ j, 0 ≤ g j) (ph : ∀ j, 0 ≤ h j)
    (bf : ∑ j ∈ range L, f j ≤ L*B)
    (bg : ∑ j ∈ range L, g j ≤ L*(1/64:ℝ))
    (bh : ∑ j ∈ range L, h j ≤ L*(1/6400:ℝ)) :
    ∃ F ⊆ range L, L ≤ 4*F.card ∧ ∀ j ∈ F, f j ≤ 13*B ∧ g j < 1 ∧ h j ≤ 1/100 := by
  let R := fun j => B⁻¹ * f j + 64*g j + 6400*h j
  have p (j) : 0 ≤ R j := by
    have := pf j
    have := pg j
    have := ph j
    unfold R;positivity
  have t : ∑ j ∈ range L, R j ≤ L*(3:ℝ) := by
    unfold R
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum]
    apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left bf (inv_nonneg.mpr bp.le))
      (mul_le_mul_of_nonneg_left bg (by norm_num : (0:ℝ) ≤ 64)))
      (mul_le_mul_of_nonneg_left bh (by norm_num : (0:ℝ) ≤ 6400))).trans
    exact le_of_eq (by field_simp; ring)
  obtain ⟨F,sub,sz,small⟩ := manyLow L l R p 3 (by norm_num) t
  refine ⟨F,sub,by omega,?_⟩
  intro j hj
  have u := small j hj
  unfold R at u
  have r := mul_nonneg (inv_nonneg.mpr bp.le) (pf j)
  refine ⟨?_,?_,?_⟩
  · rw [← div_le_iff₀ bp,div_eq_inv_mul]
    linarith [pg j,ph j]
  · linarith [ph j]
  · linarith [pg j]

lemma combinedIso {p : ℕ} (ep : P = 2^p)
    (pos : ∀ i, 0 < n i) (mono : StrictMono n)
    (aiff : ∀ b, b ∈ A ↔ b ∈ Set.range n ∧ ¬ 2*b ∣ Q)
    (hd : Dyadic A D) (sp : 0 < s) (min : ∀ b ∈ A, s ≤ b) (sa : s ∈ A)
    (q : 0 < Q) (four : 4 ∣ Q) (m : 0 < M) (aa : a < M)
    (no : ∀ b ∈ A, ¬ b ∣ Q) (guarded : Guard Q M a s C P)
    (big : (2*C+1)^2 ≤ s) (ps : P ≤ s)
    (tiny : ((2*C+1:ℝ)^2)*(2*D/s) + (D*p*2+6*D:ℝ)/P ≤ 1/128)
    (farTiny : 2*gain D M*(∑' i, wgt (i+(C+1))) ≤ 1/6400)
    (size : 1300*budget D M < φ^C)
    (tl : (∑' d, wgt (d+s)) < 1/2) (xs : x^s < 1/8) : ManyIso n Q M a := by
  intro L₀
  obtain ⟨L,h₁,h₂,h₃,h₄⟩ := ((eventually_ge_atTop L₀).and ((eventually_ge_atTop (s*Q)).and
    ((frontMass hd sp min q m aa).and (nearMass ep hd sp min q m aa no guarded big ps tiny)))).exists
  have ft := farMass hd sp min q m aa h₂ farTiny
  obtain ⟨F,sub,sz,go⟩ := threeCosts L ((Nat.mul_pos sp q).trans_le h₂)
    (freq A Q M a (Icc 1 (2*s))) (freq A Q M a (band s C))
    (fun j => ∑' i, far A (center Q M a j) s C i) _ (budgetPos D M)
    (freqPos _ _ _ _ _) (freqPos _ _ _ _ _) (fun j => tsum_nonneg (farPos _ _ _ _)) h₃ h₄ ft.2
  refine ⟨L,h₁,F,sub,sz,?_⟩
  intro j hj
  obtain ⟨f,g,h⟩ := go j hj
  apply makeWindow pos mono aiff sp min sa tl xs (by nlinarith : C < s) _
    (dvd_mul_right Q (a+M*(j+1))) (dvd_mul_of_dvd_left four _) _ g (ft.1 j (sub hj)) h
  unfold freq center at f
  linarith only [f,size]
end
end Fib267.Appendix

/- Choose -/
open scoped goldenRatio
open Real Finset Filter
namespace Fib267.Appendix
noncomputable section
open Classical
variable {n : ℕ → ℕ} {D K Q M a L s C P : ℕ} {A : Set ℕ}
lemma chooseP (D : ℕ) :
    ∃ p : ℕ, (D*p*2+6*D:ℝ)/(↑(2^p : ℕ):ℝ) ≤ 1/256 := by
  have tend := wgtSum.tendsto_atTop_zero.const_mul (6*(D:ℝ))
  rw [mul_zero] at tend
  obtain ⟨p,hp⟩ := (tend.eventually (gt_mem_nhds (show (0:ℝ) < 1/256 by norm_num))).exists
  change 6*(D:ℝ)*wgt p < 1/256 at hp
  refine ⟨p,le_trans ?_ hp.le⟩
  have hx : (1:ℝ)/2 ≤ x := by nlinarith [geoIdentity,xpos]
  have hl := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hx p
  rw [div_pow,one_pow] at hl
  push_cast
  unfold wgt
  calc
    _ ≤ 6*D*((p:ℝ)+1)*(1/2^p) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (by nlinarith [show 0 ≤ (D:ℝ)*p by positivity]) (by positivity)
    _ ≤ _ := by rw [mul_assoc];exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hl (by positivity)) (by positivity)

lemma chooseC (D M : ℕ) :
    ∃ C : ℕ, 1300*budget D M < φ^C ∧
      2*gain D M*(∑' i, wgt (i+(C+1))) ≤ 1/6400 := by
  have u := (tendsto_pow_atTop_atTop_of_one_lt one_lt_goldenRatio).eventually
    (eventually_gt_atTop (1300*budget D M))
  let G := 2*gain D M+1
  have gp : 0 < G := by unfold G gain;positivity
  obtain ⟨k,hk⟩ := eventually_atTop.mp (smallTail ((1/6400)/G) (by positivity))
  obtain ⟨C,sc,kc⟩ := (u.and (eventually_ge_atTop k)).exists
  refine ⟨C,sc,?_⟩
  have t := (lt_div_iff₀ gp).mp (hk (C+1) (by omega))
  unfold G at t
  linarith only [t,show 0 ≤ ∑' i, wgt (i+(C+1)) from tsum_nonneg fun i => wgtPos _]

lemma chooseS (D C P p : ℕ) (hp : (D*p*2+6*D:ℝ)/P ≤ 1/256) :
    ∀ᶠ s : ℕ in atTop, (2*C+1)^2 ≤ s ∧ P ≤ s ∧
    ((2*C+1:ℝ)^2)*(2*D/s) + (D*p*2+6*D:ℝ)/P ≤ 1/128 ∧
    (∑' d, wgt (d+s)) < 1/2 ∧ x^s < 1/8 := by
  have tx := tendsto_pow_atTop_nhds_zero_of_lt_one xpos.le xlt
  obtain ⟨k,hk⟩ := exists_nat_gt (256*(2*C+1:ℝ)^2*(2*D))
  filter_upwards [eventually_ge_atTop ((2*C+1)^2),eventually_ge_atTop P,
    eventually_ge_atTop k,smallTail (1/2) (by norm_num),
    tx.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/8))] with s big ps ks tl xs
  refine ⟨big,ps,?_,tl,xs⟩
  have sp : 0 < s := lt_of_lt_of_le (by positivity) big
  have l : (2*C+1:ℝ)^2*(2*D/s) ≤ 1/256 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [hk.trans_le (Nat.cast_le.mpr ks)]
  linarith only [l,hp]

lemma standardPeriod (n : ℕ → ℕ) (pos : ∀ i, 0 < n i) (kp : 0 < K) :
    GoodPeriod n K (4*K.factorial) := by
  refine ⟨kp,?_,dvd_mul_right _ _,?_,?_⟩
  · exact Nat.le_of_dvd (by positivity) (dvd_mul_of_dvd_right (Nat.dvd_factorial kp le_rfl) _)
  · calc
      _ ≤ 2^2*(2^K)^K := Nat.mul_le_mul (by decide)
          ((Nat.factorial_le_pow K).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le K))
      _ ≤ _ := by rw [← pow_mul,← pow_add];exact Nat.pow_le_pow_right (by decide) (by nlinarith)
  · exact fun i hi => Nat.mul_dvd_mul (by decide) (Nat.dvd_factorial (pos i) hi)

lemma boundedDivisor {b k : ℕ} (no : ¬2^k ∣ b) (q : 2^k ∣ Q) (dv : b ∣ Q) :
    2*b ∣ Q := by
  obtain ⟨v,rfl⟩ := dv
  by_cases h : Even v
  · exact (mul_comm b 2) ▸ (Nat.mul_dvd_mul_left b (even_iff_two_dvd.mp h))
  have odd : Odd v := by simpa using h
  exact (no (((Nat.coprime_two_left.mpr odd).pow_left k).dvd_of_dvd_mul_right q)).elim
end
end Fib267.Appendix

/- Isolation -/
open scoped goldenRatio
open Real Finset Filter
namespace Fib267.Appendix
noncomputable section
open Classical
variable {n : ℕ → ℕ} {D K Q M a L s C P : ℕ} {A : Set ℕ}
theorem isolationBounded (pos : ∀ i, 0 < n i) (mono : StrictMono n)
    (hd : Dyadic (Set.range n) D) (lo : ¬ HighTwo n) : WindowEstimate n (total n) := by
  unfold HighTwo at lo
  push Not at lo
  obtain ⟨k,nod⟩ := lo
  obtain ⟨p,hp⟩ := chooseP D
  let P := 2^p
  let M := stepMod P
  have m : 0 < M := stepPos P
  obtain ⟨C,size,farTiny⟩ := chooseC D M
  obtain ⟨S,hs⟩ := eventually_atTop.mp (chooseS D C P p hp)
  refine ⟨M,m,?_⟩
  intro K₀
  let K := K₀+S+2^k+P^(2*C+1)+1
  have kp : 0 < K := Nat.succ_pos _
  let Q := 4*K.factorial
  have per : GoodPeriod n K Q := standardPeriod n pos kp
  have q := kp.trans_le per.2.1
  have two : 2^k ∣ Q := dvd_mul_of_dvd_right (Nat.dvd_factorial (by positivity) (by unfold K;omega)) _
  let A : Set ℕ := {b | b ∈ Set.range n ∧ ¬2*b ∣ Q}
  have no (b) (hb : b ∈ A) : ¬ b ∣ Q := by
    obtain ⟨⟨i,rfl⟩,h⟩ := hb
    exact fun dvd => h (boundedDivisor (nod i) two dvd)
  have ex : ∃ b, b ∈ A := by
    refine ⟨n (Q+1),⟨_,rfl⟩,?_⟩
    intro dv
    exact (Nat.not_succ_le_self Q) (((mono.id_le (Q+1)).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))).trans (Nat.le_of_dvd q dv))
  let s := Nat.find ex
  have sa : s ∈ A := Nat.find_spec ex
  have min (b) (hb : b ∈ A) : s ≤ b := Nat.find_min' ex hb
  have ks : K < s := by
    obtain ⟨i,ei⟩ := sa.1
    exact lt_of_not_ge fun e => sa.2 (by rw [← ei];exact per.2.2.2.2 i (by omega))
  have sp := kp.trans ks
  have hA : Dyadic A D := fun u hu F hf => hd u hu F fun b hb =>
    ⟨(hf b hb).1.1,(hf b hb).2⟩
  obtain ⟨big,ps,tiny,tl,xs⟩ := hs s (by unfold K at ks;omega)
  have large (b) (hb : b ∈ primesTo P) : b^(2*C+1) ∣ Q := by
    obtain ⟨l,pb⟩ := mem_filter.mp hb
    have le : b ≤ P := Nat.le_of_lt_succ (mem_range.mp l)
    have bd := Nat.pow_le_pow_left le (2*C+1)
    exact dvd_mul_of_dvd_right (Nat.dvd_factorial (pow_pos pb.pos _) (by unfold K;omega)) _
  obtain ⟨a,aa,guarded⟩ := mkGuard q large s
  exact ⟨K,by unfold K;omega,Q,per,a,aa,combinedIso (p := p) rfl pos mono
    (fun _ => Iff.rfl) hA sp min sa q per.2.2.1 m aa no guarded big ps tiny farTiny size tl xs⟩

theorem isolationBound : IsolationBound := by
  intro n pos mono D hd
  by_cases hi : HighTwo n
  · exact isolationHighTwo pos mono hd hi
  exact isolationBounded pos mono hd hi

theorem dyadicIrrational (n : ℕ → ℕ) (pos : ∀ i, 0 < n i) (mono : StrictMono n)
    (D : ℕ) (hd : Dyadic (Set.range n) D) :
    Irrational (∑' i, (1 : ℝ) / Nat.fib (n i)) :=
  dyadicOfEstimates returnBound isolationBound n pos mono D hd

theorem erdos267 (n : ℕ → ℕ) (pos : ∀ i, 0 < n i) (mono : StrictMono n)
    (r : ℝ) (hr : 1 < r) (gap : ∀ i, r ≤ (n (i+1) : ℝ) / n i) :
    Irrational (∑' i, (1 : ℝ) / Nat.fib (n i)) :=
  ratioGapOfEstimates returnBound isolationBound n pos mono r hr gap
end
end Fib267.Appendix

/- Explicit -/
namespace Fib267.Appendix

-- Existential form with convergence included explicitly.
theorem dyadicHasSum (n : ℕ → ℕ) (pos : ∀ i, 0 < n i) (mono : StrictMono n)
    (D : ℕ) (hd : Dyadic (Set.range n) D) :
    ∃ z : ℝ, HasSum (fun i => (1 : ℝ) / Nat.fib (n i)) z ∧ Irrational z := by
  have irr := dyadicIrrational n pos mono D hd
  refine ⟨_,?_,irr⟩
  apply Summable.hasSum
  by_contra h
  exact irr.ne_zero (tsum_eq_zero_of_not_summable h)

theorem erdos267HasSum (n : ℕ → ℕ) (pos : ∀ i, 0 < n i) (mono : StrictMono n)
    (r : ℝ) (hr : 1 < r) (gap : ∀ i, r ≤ (n (i+1) : ℝ) / n i) :
    ∃ z : ℝ, HasSum (fun i => (1 : ℝ) / Nat.fib (n i)) z ∧ Irrational z := by
  obtain ⟨D,_,hd⟩ := gapDyadic n mono r hr (fun i => (le_div_iff₀
    (by exact_mod_cast pos i : (0 : ℝ) < n i)).mp (gap i))
  exact dyadicHasSum n pos mono D hd
end Fib267.Appendix

/- Simultaneous multiplicative perturbations -/
open Finset
namespace Fib267.Appendix
noncomputable section
open Classical

/-- Least number of dyadic intervals needed to cover a factor of 2r². -/
def expansionSteps (r : ℝ) : ℕ :=
  Nat.find (show ∃ k : ℕ, 2*r^2 ≤ (2:ℝ)^k from by
    obtain ⟨k,h⟩ := pow_unbounded_of_one_lt (2*r^2) (by norm_num : (1:ℝ) < 2)
    exact ⟨k,h.le⟩)

theorem expansionSteps_spec (r : ℝ) :
    2*r^2 ≤ (2:ℝ)^expansionSteps r ∧
    ∀ k : ℕ, 2*r^2 ≤ (2:ℝ)^k → expansionSteps r ≤ k := by
  unfold expansionSteps
  have ex : ∃ k : ℕ, 2*r^2 ≤ (2:ℝ)^k := by
    obtain ⟨k,h⟩ := pow_unbounded_of_one_lt (2*r^2) (by norm_num : (1:ℝ) < 2)
    exact ⟨k,h.le⟩
  exact ⟨Nat.find_spec ex,fun _ h => Nat.find_min' ex h⟩

/-- Each distinct output in a dyadic interval has a distinct representative
in the enlarged preimage interval. No injectivity of b is needed. -/
theorem perturbationCount {A : Set ℕ} {D : ℕ} (hd : Dyadic A D)
    (r : ℝ) (hr : 1 ≤ r) (b : ℕ → ℕ)
    (move : ∀ a ∈ A, (a:ℝ)/r ≤ b a ∧ (b a:ℝ) ≤ r*a) :
    Dyadic (b '' A) (D * expansionSteps r) := by
  have rp : 0 < r := by linarith
  intro s hs F hf
  choose! g hg he using fun y hy => (hf y hy).1
  have inj : Set.InjOn g F := by
    intro i hi j hj eq
    exact (he i hi).symm.trans ((congrArg b eq).trans (he j hj))
  let t := ⌈(s:ℝ)/r⌉₊
  have tp : 0 < t := Nat.ceil_pos.mpr (by positivity)
  rw [← card_image_of_injOn inj]
  apply (dyadicFinite hd (expansionSteps r) t tp (F.image g) ?_).1
  intro a ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
  obtain ⟨h1,h2⟩ := move _ (hg y hy)
  rw [he y hy] at h1 h2
  have l : (s:ℝ) ≤ y := by exact_mod_cast (hf y hy).2.1
  have u : (y:ℝ) < 2*s := by exact_mod_cast (hf y hy).2.2
  refine ⟨hg y hy,Nat.ceil_le.mpr ((div_le_iff₀ rp).mpr (by linarith)),?_⟩
  have st := (div_le_iff₀ rp).mp (show (s:ℝ)/r ≤ t from Nat.le_ceil _)
  have z : (g y:ℝ) < 2^expansionSteps r * (t:ℝ) := by
    calc
      _ ≤ y*r := (div_le_iff₀ rp).mp h1
      _ < 2*s*r := mul_lt_mul_of_pos_right u rp
      _ ≤ 2*((t:ℝ)*r)*r := mul_le_mul_of_nonneg_right (by linarith) rp.le
      _ = 2*r^2*t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (expansionSteps_spec r).1 (Nat.cast_nonneg _)
  exact_mod_cast z

/-- Simultaneous multiplicative perturbation of every index. The sequence m
enumerates the entire image in increasing order, counting collisions once. -/
theorem perturbationHasSum {A : Set ℕ} {D : ℕ} (inf : A.Infinite)
    (pos : ∀ a ∈ A, 0 < a) (hd : Dyadic A D)
    (r : ℝ) (hr : 1 ≤ r) (b : ℕ → ℕ)
    (move : ∀ a ∈ A, (a:ℝ)/r ≤ b a ∧ (b a:ℝ) ≤ r*a) :
    (b '' A).Infinite ∧ Dyadic (b '' A) (D * expansionSteps r) ∧
    ∃ m : ℕ → ℕ, StrictMono m ∧ Set.range m = b '' A ∧
      ∃ z : ℝ, HasSum (fun i => (1:ℝ) / Nat.fib (m i)) z ∧ Irrational z := by
  have rp : 0 < r := by linarith
  have unb : (b '' A).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro j
    obtain ⟨a,ha,ja⟩ := inf.exists_gt ⌈(j:ℝ)*r⌉₊
    have le := (div_le_iff₀ rp).mp (move a ha).1
    have z := (Nat.le_ceil ((j:ℝ)*r)).trans_lt (Nat.cast_lt.mpr ja)
    refine ⟨b a,⟨a,ha,rfl⟩,?_⟩
    exact Nat.cast_lt.mp (lt_of_mul_lt_mul_right (z.trans_le le) rp.le)
  have h := perturbationCount hd r hr b move
  letI := unb.to_subtype
  let m := (Subtype.val : (b '' A) → ℕ) ∘ Nat.Subtype.orderIsoOfNat (b '' A)
  have sm : StrictMono m := (Subtype.strictMono_coe _).comp (OrderIso.strictMono _)
  have ran : Set.range m = b '' A := Nat.Subtype.coe_comp_ofNat_range
  have pm (i) : 0 < m i := by
    have mi : m i ∈ b '' A := ran ▸ Set.mem_range_self i
    obtain ⟨a,ha,e⟩ := mi
    have pa := pos a ha
    rw [← e]
    exact Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) (move a ha).1)
  exact ⟨unb,h,m,sm,ran,dyadicHasSum m pm sm _ (by rw [ran];exact h)⟩
 
/-- In particular, the ratio gap need only hold before perturbation. -/
theorem erdos267Perturbed (n : ℕ → ℕ) (pos : ∀ i, 0 < n i) (mono : StrictMono n)
    (c : ℝ) (hc : 1 < c) (gap : ∀ i, c ≤ (n (i+1) : ℝ) / n i)
    (r : ℝ) (hr : 1 ≤ r) (b : ℕ → ℕ)
    (move : ∀ a ∈ Set.range n, (a:ℝ)/r ≤ b a ∧ (b a:ℝ) ≤ r*a) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ Set.range m = b '' (Set.range n) ∧
      ∃ z : ℝ, HasSum (fun i => (1:ℝ) / Nat.fib (m i)) z ∧ Irrational z := by
  obtain ⟨D,_,hd⟩ := gapDyadic n mono c hc (fun i => (le_div_iff₀
    (by exact_mod_cast pos i : (0 : ℝ) < n i)).mp (gap i))
  have positive : ∀ a ∈ Set.range n, 0 < a := by
    rintro a ⟨i,rfl⟩
    exact pos i
  exact (perturbationHasSum (Set.infinite_range_of_injective mono.injective)
    positive hd r hr b move).2.2
end
end Fib267.Appendix

/- Dependency audit -/
#print axioms Fib267.cassini
#print axioms Fib267.telescope
#print axioms Fib267.chainSum
#print axioms Fib267.chainForm
#print axioms Fib267.irrational_chain
#print axioms Fib267.irrational_chains
#print axioms Fib267.normGap
#print axioms Fib267.Appendix.Pair.int
#print axioms Fib267.Appendix.Pair.add
#print axioms Fib267.Appendix.Pair.sub
#print axioms Fib267.Appendix.Pair.mul
#print axioms Fib267.Appendix.Pair.pow
#print axioms Fib267.Appendix.Pair.sum
#print axioms Fib267.Appendix.Pair.small
#print axioms Fib267.Appendix.units
#print axioms Fib267.Appendix.inverseUnits
#print axioms Fib267.Appendix.radical
#print axioms Fib267.Appendix.prefixPair
#print axioms Fib267.Appendix.exactReturn
#print axioms Fib267.Appendix.returnEstimate
#print axioms Fib267.Appendix.recoverPast
#print axioms Fib267.Appendix.gapDyadic
#print axioms Fib267.Appendix.dyadicFinite
#print axioms Fib267.Appendix.congruenceCount
#print axioms Fib267.Appendix.countPlus
#print axioms Fib267.Appendix.countMinus
#print axioms Fib267.Appendix.xpos
#print axioms Fib267.Appendix.xlt
#print axioms Fib267.Appendix.blockBound
#print axioms Fib267.Appendix.early
#print axioms Fib267.Appendix.late
#print axioms Fib267.Appendix.separated
#print axioms Fib267.Appendix.noReturn
#print axioms Fib267.Appendix.binetHits
#print axioms Fib267.Appendix.frozen
#print axioms Fib267.Appendix.centralPositive
#print axioms Fib267.Appendix.uniqueOdd
#print axioms Fib267.Appendix.chainPartition
#print axioms Fib267.Appendix.halfIndex
#print axioms Fib267.Appendix.offsetUnique
#print axioms Fib267.Appendix.localChoice
#print axioms Fib267.Appendix.simultaneousChoice
#print axioms Fib267.Appendix.onlyForced
#print axioms Fib267.Appendix.offsetCount
#print axioms Fib267.Appendix.pairsAtIndex
#print axioms Fib267.Appendix.finiteCount
#print axioms Fib267.Appendix.geoIdentity
#print axioms Fib267.Appendix.tailStep
#print axioms Fib267.Appendix.tailCostBound
#print axioms Fib267.Appendix.tailFinite
#print axioms Fib267.Appendix.discrepancyPair
#print axioms Fib267.Appendix.zeroDiscrepancy
#print axioms Fib267.Appendix.meet
#print axioms Fib267.Appendix.incompatible
#print axioms Fib267.Appendix.classificationOfEstimates
#print axioms Fib267.Appendix.dyadicOfEstimates
#print axioms Fib267.Appendix.ratioGapOfEstimates
#print axioms Fib267.Appendix.maskSum
#print axioms Fib267.Appendix.oddBase
#print axioms Fib267.Appendix.eventualSum
#print axioms Fib267.Appendix.eventualIrrational
#print axioms Fib267.Appendix.eventualValue
#print axioms Fib267.Appendix.eventualInField
#print axioms Fib267.Appendix.fieldIffOfEstimates

#print axioms Fib267.Appendix.atom_hit
#print axioms Fib267.Appendix.atom_miss
#print axioms Fib267.Appendix.atom_info
#print axioms Fib267.Appendix.atom_shift
#print axioms Fib267.Appendix.coeff_expand
#print axioms Fib267.Appendix.coeff_zero
#print axioms Fib267.Appendix.indexSeries
#print axioms Fib267.Appendix.massFinite
#print axioms Fib267.Appendix.centerBound
#print axioms Fib267.Appendix.centerMono
#print axioms Fib267.Appendix.byMultiples
#print axioms Fib267.Appendix.atomCount
#print axioms Fib267.Appendix.futureCounts
#print axioms Fib267.Appendix.pastCounts
#print axioms Fib267.Appendix.futureAverage
#print axioms Fib267.Appendix.pastAverage
#print axioms Fib267.Appendix.futureSeries
#print axioms Fib267.Appendix.matrixBound
#print axioms Fib267.Appendix.pastControl
#print axioms Fib267.Appendix.rhoPos
#print axioms Fib267.Appendix.rhoFour
#print axioms Fib267.Appendix.rhoLt
#print axioms Fib267.Appendix.weightSum
#print axioms Fib267.Appendix.afterPos
#print axioms Fib267.Appendix.fourth
#print axioms Fib267.Appendix.futureControl
#print axioms Fib267.Appendix.manyLow
#print axioms Fib267.Appendix.smallProduct
#print axioms Fib267.Appendix.productEstimate
#print axioms Fib267.Appendix.returnBound
#print axioms Fib267.Appendix.ratioGapOfIsolation
#print axioms Fib267.Appendix.fieldIffOfIsolation
#print axioms Fib267.Appendix.frequentExactReturn
#print axioms Fib267.Appendix.reverseAtom
#print axioms Fib267.Appendix.retroCount
#print axioms Fib267.Appendix.retroAverage
#print axioms Fib267.Appendix.rcPos
#print axioms Fib267.Appendix.baseLimit
#print axioms Fib267.Appendix.revBound
#print axioms Fib267.Appendix.centralCoeff
#print axioms Fib267.Appendix.directIso
#print axioms Fib267.Appendix.recordPeriod
#print axioms Fib267.Appendix.isolationHighTwo
#print axioms Fib267.Appendix.irrationalHighTwo
#print axioms Fib267.Appendix.stepPos
#print axioms Fib267.Appendix.mkGuard
#print axioms Fib267.Appendix.cntPos
#print axioms Fib267.Appendix.liveMem
#print axioms Fib267.Appendix.valBound
#print axioms Fib267.Appendix.emptyLive
#print axioms Fib267.Appendix.valRange
#print axioms Fib267.Appendix.cancelLive
#print axioms Fib267.Appendix.cntBound
#print axioms Fib267.Appendix.wgtSum
#print axioms Fib267.Appendix.wgtPos
#print axioms Fib267.Appendix.smallTail
#print axioms Fib267.Appendix.seriesBound
#print axioms Fib267.Appendix.initVal
#print axioms Fib267.Appendix.freqPos
#print axioms Fib267.Appendix.freqEq
#print axioms Fib267.Appendix.oneFreq
#print axioms Fib267.Appendix.totalInc
#print axioms Fib267.Appendix.bandInc
#print axioms Fib267.Appendix.massSet
#print axioms Fib267.Appendix.aggregate
#print axioms Fib267.Appendix.budgetPos
#print axioms Fib267.Appendix.frontMass
#print axioms Fib267.Appendix.nearMass
#print axioms Fib267.Appendix.singleMass
#print axioms Fib267.Appendix.farPos
#print axioms Fib267.Appendix.farMass
#print axioms Fib267.Appendix.makeWindow
#print axioms Fib267.Appendix.threeCosts
#print axioms Fib267.Appendix.combinedIso
#print axioms Fib267.Appendix.chooseP
#print axioms Fib267.Appendix.chooseC
#print axioms Fib267.Appendix.chooseS
#print axioms Fib267.Appendix.standardPeriod
#print axioms Fib267.Appendix.boundedDivisor
#print axioms Fib267.Appendix.isolationBounded
#print axioms Fib267.Appendix.isolationBound
#print axioms Fib267.Appendix.dyadicIrrational
#print axioms Fib267.Appendix.erdos267
#print axioms Fib267.Appendix.dyadicHasSum
#print axioms Fib267.Appendix.erdos267HasSum
#check Fib267.Appendix.returnBound
#check Fib267.Appendix.isolationBound
#check Fib267.Appendix.dyadicIrrational
#check Fib267.Appendix.erdos267
#check Fib267.Appendix.dyadicHasSum
#check Fib267.Appendix.erdos267HasSum
#print axioms Fib267.Appendix.expansionSteps_spec
#print axioms Fib267.Appendix.perturbationCount
#print axioms Fib267.Appendix.perturbationHasSum
#print axioms Fib267.Appendix.erdos267Perturbed
#check Fib267.Appendix.perturbationHasSum
#check Fib267.Appendix.erdos267Perturbed

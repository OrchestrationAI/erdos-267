module

public import Mathlib.Analysis.SpecificLimits.Fibonacci
public import Mathlib.NumberTheory.Real.Irrational

public section

/- Reciprocal Fibonacci sums under perturbations. C. M. Hong, doi:10.5281/zenodo.25463323. -/
namespace Hong267

theorem perturbed (n : ℕ → ℕ) (pos : ∀ i, 0 < n i) (mono : StrictMono n)
    (c : ℝ) (hc : 1 < c) (gap : ∀ i, c ≤ (n (i+1) : ℝ) / n i)
    (r : ℝ) (hr : 1 ≤ r) (b : ℕ → ℕ)
    (move : ∀ a ∈ Set.range n, (a:ℝ)/r ≤ b a ∧ (b a:ℝ) ≤ r*a) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ Set.range m = b '' (Set.range n) ∧
      ∃ z : ℝ, HasSum (fun i => (1:ℝ) / Nat.fib (m i)) z ∧ Irrational z :=
  by sorry

end Hong267

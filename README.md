# Erdős 267 · Reciprocal Fibonacci sums under perturbations

[Paper and proof archive](https://doi.org/10.5281/zenodo.25463323) · [Problem statement](https://www.erdosproblems.com/267) · [Research catalogue](https://github.com/OrchestrationAI/mathematics)

For a strictly increasing sequence of positive indices with a fixed ratio gap above one, perturb each index by a bounded multiplicative factor. The sum of reciprocal Fibonacci numbers over the distinct output indices converges to an irrational limit.

## Check this repository

[Challenge](Challenge.lean) · [Solution](Solution.lean) · [Proof source](Erdos267_IsolationBound.lean) · [Scope and provenance](formalization.yaml)

With Git, elan and a Linux environment supporting bubblewrap, run the following commands from a fresh clone. The toolchain and Mathlib revision are pinned.

```sh
lake exe cache get
lake build
lake comparator
```

The repository ports the published development to Lean 4.37.1. The deliberate `sorry` placeholders in the challenge specify the comparison targets. The solution proves those statements from the proof source. The comparison isolates bounded perturbations of a ratio-gap sequence.

## Published proof guide

Start with `Fib267.Appendix.erdos267Perturbed` in `Erdos267_IsolationBound.lean`. The general stability theorem `Fib267.Appendix.perturbationHasSum` assumes a bounded number of input indices per dyadic interval. The unrestricted density-zero question remains open. The paper’s conditional Theorem 4 is separate.

## Reproduce the published proof

Download `Proof_of_Erdős_267.zip` from [Zenodo](https://zenodo.org/records/25463323) and extract it. With Git and elan installed, enter the `Lean` directory and run

```sh
lake exe cache get
lake build
lake env lean Erdos267_IsolationBound.lean
```

The published sources target Lean 4.29.0 and Mathlib v4.29.0. The archive is the reference version for the paper.

## Credits

**Author and contributor** · [C. M. Hong](https://github.com/cm-hong) ([ORCID](https://orcid.org/0009-0008-3012-2822))  
**Research programme** · [OrchestrationAI.com](https://OrchestrationAI.com), Abu Dhabi, UAE  
**Research assistance** · Orchestration AI, Orly AI, Anthropic and OpenAI

-- Prove2me | Theorems.hex_a0.hex_66.Thm_SampMinEnt_lemma_6_15
-- name    : SampMinEnt.lemma_6_15
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:10:40.212209+00:00
-- url     : https://prove2.me/theorems/a0667cd4-bf16-5c12-8bd5-304dd59703ef
-- title:
--   Lemma 6.15 (corrected: $\varepsilon>0$), p. 38 — an $(n,\xi,\varepsilon)$-sampler is an $(n,\xi,\sqrt\varepsilon,\sqrt\varepsilon)$-parallel sampler
-- statement:
--   Let $\varepsilon>0$ and $\xi\in[0,1]$. Every $(n,\xi,\varepsilon)$-sampler supported on subsets of size $r$ is an $(n,\xi,\sqrt\varepsilon,\sqrt\varepsilon)$-parallel sampler (for every $M$).
--
--   Logarithms are binary.
--
--   Differences from the source:
--   - correction: for every ε ≥ 0 → ε > 0; reason: false at ε = 0: the point mass on S = [n] with ξ > 0 is an (n, ξ, 0)-sampler (its failure event (1/n)Σβ ≤ (1/n)Σβ − ξ is empty), but an (n, ξ, 0, 0)-parallel sampler needs Pr_S[ω(B) ≥ 0] ≤ 0 while ω(B) ≥ 0 always, so the probability is 1. The proof's Markov step with c = √ε needs ε > 0. Excluded case: ε = 0. See DISPROOF.md
--   - encoding: ξ ∈ [0,1] in Definition 6.14 (and Lemma 2.2) → hypothesis ξ ∈ [0,1]; reason: the domain of the sampler parameter
--   - encoding: P_S completely supported on subsets of the same size (Definition 2.1), |S| entering as a number → a fixed size r ≥ 1 as a parameter of the sampler predicate, |S| written r; reason: Definition 2.1's convention; r ≥ 1 makes 1/|S| and κ finite
-- source:
--   R. König, R. Renner, Sampling of min-entropy relative to quantum knowledge, arXiv:0712.4291v1, Lemma 6.15, p. 38 (PDF 38)

import Mathlib
import Definitions.hex_1a.hex_59.Def_SampMinEnt_Samplers

open Matrix
open scoped ComplexOrder

/-!
König, Renner, arXiv:0712.4291v1, Lemma 6.15, p. 38: "A (n, ξ, ε)-sampler is a
(n, ξ, √ε, √ε)-parallel sampler." Proof: "Markov's inequality Pr[Z ≥ c] ≤ E[Z]/c with c = √ε".
Correction: the printed lemma is false at ε = 0. The point mass on S = [n] with ξ > 0 is an
(n, ξ, 0)-sampler (the event (1/n)Σβ ≤ (1/n)Σβ − ξ is empty), but an (n, ξ, 0, 0)-parallel sampler
needs Pr_S[ω(B) ≥ 0] ≤ 0, while ω(B) ≥ 0 always holds, so this probability is 1. Markov's inequality
with c = √ε needs ε > 0, which is assumed. ξ ∈ [0, 1] as in Definition 6.14.
-/

namespace SampMinEnt

/-- Lemma 6.15 (corrected: `ε > 0`). -/
theorem lemma_6_15 (n r : ℕ) (ξ ε : ℝ) (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) (hε : 0 < ε)
    (P : Finset (Fin n) → ℝ) (hP : IsSampler n r ξ ε P) :
    IsParallelSampler n r ξ (Real.sqrt ε) (Real.sqrt ε) P := by sorry

end SampMinEnt

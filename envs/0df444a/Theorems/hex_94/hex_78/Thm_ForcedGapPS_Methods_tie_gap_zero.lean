-- Prove2me | Theorems.hex_94.hex_78.Thm_ForcedGapPS_Methods_tie_gap_zero
-- name    : ForcedGapPS.Methods.tie_gap_zero
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:46:58.698473+00:00
-- url     : https://prove2.me/theorems/9478b895-41ae-5990-8c3a-9d4b7b4568ac
-- title:
--   Footnote 4 (PDF 3) — $\text{Gap}=0$ for non-erasure instances with tied logically distinct solutions
-- statement:
--   1. For every decoder, decoding problem and syndrome: if two corrections $e,e'$ found by converged runs have distinct logical classes $A\cdot e\ne A\cdot e'$ and exactly the same likelihood $\mathbb P[e]=\mathbb P[e']$, and this likelihood is the largest likelihood of any found correction, then $\text{Gap}=0$.
--   2. This happens for non-erasure instances: there are a decoding problem, a syndrome and a decoder whose baseline run converges and which find two corrections of distinct logical classes with the same positive likelihood, and for which $\text{Gap}=0$.
--
--   Differences from the source:
--   - reading: "two logically distinct solutions are found with exactly the same likelihood" → the common likelihood is the largest likelihood among the found corrections; reason: a tie below the top two classes does not change the Gap; the footnote explains Gap = 0, which a tie produces only at the top
--   - reading: "it is also possible to have Gap = 0 for non-erasure shots … and indeed, such instances are found in testing" → existence of a decoding problem, syndrome and decoder (non-erasure) with a tie of positive likelihood and Gap = 0; the empirical observation is not stated; reason: "possible" is an existence claim; the positive likelihood keeps the example away from the P = 0 convention; "found in testing" is about the numerical experiments
--   - reading: Gap = log P[λ^(0)] − log P[λ^(1)] (Eq. (4)) when |Λ| ≥ 2, undefined if P[λ^(0)] = P[λ^(1)] = 0 → Gap = 0 when |Λ| ≥ 2 and P[λ^(0)] = 0 (hence P[λ^(1)] = 0); reason: the paper does not cover this case; the two top classes then tie, and footnote 4 assigns Gap = 0 to ties
--   - encoding: Gap ∈ ℝ ∪ {∞}, log of a likelihood → Gap ∈ EReal; class likelihoods in [0, ∞] (ENNReal) with log 0 = −∞, so Gap = +∞ when P[λ^(1)] = 0 < P[λ^(0)]; T ∈ ℝ with 0 ≤ T, compared in EReal; reason: Lean convention; the same values wherever the paper's expression is defined
--   - encoding: a decoder that operates on arbitrary decoding instances (H, A, p, σ) and either returns a valid correction or gives up → a structure Decoder N K: a function from instances with N faults and K observables (any number of detectors) to Option (𝔽₂^N), with the hypothesis that a returned e satisfies H·e = σ; the statement quantifies over every such decoder; reason: the runs used by the strategy all have N faults and K observables; one correction per run, as in the Methods
--   - generalization: a decoding instance is a syndrome σ ∈ F_2^M with an unobserved fault configuration f, H·f = σ (PDF 2) → every syndrome σ ∈ 𝔽₂^M (no f with H·f = σ required); reason: the statement does not use f; restricted to syndromes σ = H·f it is the paper's claim, and the paper itself considers syndromes inconsistent with the model (footnote 3)
-- source:
--   Wills, Yoder, Chuang, Forced Gap Post-Selection for Quantum LDPC Codes and their Operations, arXiv:2605.20346v2, Footnote 4, PDF 3 (Gap = 0 for non-erasure shots with tied logically distinct solutions)

import Mathlib
import Definitions.hex_44.hex_eb.Def_ForcedGapPS_Methods_DecodingProblem
import Definitions.hex_61.hex_61.Def_ForcedGapPS_Methods_ForcedGap

open Matrix

namespace ForcedGapPS.Methods

/-- Footnote 4 (arXiv:2605.20346v2, PDF 3): `Gap = 0` is possible for non-erasure instances when two
logically distinct solutions are found with exactly the same likelihood.

1. For every decoder and instance: if two found corrections `e, e'` have distinct logical classes
   `A·e ≠ A·e'`, the same likelihood `P[e] = P[e']`, and this likelihood is the largest likelihood
   of any found correction, then `Gap = 0`.
2. There exist a decoding problem, a syndrome and a decoder whose baseline run converges
   (a non-erasure instance) and which find two corrections of distinct logical classes with the
   same positive likelihood, and for which `Gap = 0`. -/
theorem tie_gap_zero :
    (∀ {M N K : ℕ} (dec : Decoder N K) (D : DecodingProblem M N K) (σ : Fin M → ZMod 2)
        (e e' : Fin N → ZMod 2),
        e ∈ dec.found D σ → e' ∈ dec.found D σ → D.A *ᵥ e ≠ D.A *ᵥ e' → D.prob e = D.prob e' →
        (∀ e'' ∈ dec.found D σ, D.prob e'' ≤ D.prob e) →
          dec.gap D σ = 0) ∧
    (∃ (M N K : ℕ) (dec : Decoder N K) (D : DecodingProblem M N K) (σ : Fin M → ZMod 2)
        (e0 e e' : Fin N → ZMod 2),
        dec.baseline D σ = some e0 ∧ e ∈ dec.found D σ ∧ e' ∈ dec.found D σ ∧
        D.A *ᵥ e ≠ D.A *ᵥ e' ∧ D.prob e = D.prob e' ∧ 0 < D.prob e ∧
        dec.gap D σ = 0) := by sorry

end ForcedGapPS.Methods

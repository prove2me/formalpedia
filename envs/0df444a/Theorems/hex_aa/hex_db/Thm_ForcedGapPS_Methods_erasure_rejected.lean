-- Prove2me | Theorems.hex_aa.hex_db.Thm_ForcedGapPS_Methods_erasure_rejected
-- name    : ForcedGapPS.Methods.erasure_rejected
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:46:10.108704+00:00
-- url     : https://prove2.me/theorems/aadbca7e-3e29-5019-9e95-233ef4ce6fcf
-- title:
--   Methods, Forced gap post-selection (PDF 3) — erasures are rejected for every $T>0$
-- statement:
--   For every decoder, decoding problem $(H,A,p)$ and syndrome $\sigma$: if the baseline run is un-converged (an erasure), then $\text{Gap}=0$ and Forced Gap $(T)$ rejects the instance for every threshold $T>0$.
--
--   Differences from the source:
--   - encoding: Gap ∈ ℝ ∪ {∞}, log of a likelihood → Gap ∈ EReal; class likelihoods in [0, ∞] (ENNReal) with log 0 = −∞, so Gap = +∞ when P[λ^(1)] = 0 < P[λ^(0)]; T ∈ ℝ with 0 ≤ T, compared in EReal; reason: Lean convention; the same values wherever the paper's expression is defined
--   - encoding: a decoder that operates on arbitrary decoding instances (H, A, p, σ) and either returns a valid correction or gives up → a structure Decoder N K: a function from instances with N faults and K observables (any number of detectors) to Option (𝔽₂^N), with the hypothesis that a returned e satisfies H·e = σ; the statement quantifies over every such decoder; reason: the runs used by the strategy all have N faults and K observables; one correction per run, as in the Methods
--   - generalization: a decoding instance is a syndrome σ ∈ F_2^M with an unobserved fault configuration f, H·f = σ (PDF 2) → every syndrome σ ∈ 𝔽₂^M (no f with H·f = σ required); reason: the statement does not use f; restricted to syndromes σ = H·f it is the paper's claim, and the paper itself considers syndromes inconsistent with the model (footnote 3)
-- source:
--   Wills, Yoder, Chuang, Forced Gap Post-Selection for Quantum LDPC Codes and their Operations, arXiv:2605.20346v2, Methods, Forced gap post-selection, PDF 3 (erasures rejected for T > 0)

import Mathlib
import Definitions.hex_44.hex_eb.Def_ForcedGapPS_Methods_DecodingProblem
import Definitions.hex_61.hex_61.Def_ForcedGapPS_Methods_ForcedGap

open Matrix

namespace ForcedGapPS.Methods

/-- Methods, Forced gap post-selection (arXiv:2605.20346v2, PDF 3): erasures are always rejected
when `T` is positive. If the baseline run is un-converged then `Gap = 0`, and Forced Gap (T)
rejects for every `T > 0`. -/
theorem erasure_rejected {M N K : ℕ} (dec : Decoder N K) (D : DecodingProblem M N K)
    (σ : Fin M → ZMod 2) (h0 : dec.baseline D σ = none) (T : ℝ) (hT : 0 < T) :
    dec.gap D σ = 0 ∧ dec.Rejects D σ T := by sorry

end ForcedGapPS.Methods

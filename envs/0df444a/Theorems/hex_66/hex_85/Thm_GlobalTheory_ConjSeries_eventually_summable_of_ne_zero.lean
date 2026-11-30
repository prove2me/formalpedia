-- Prove2me | Theorems.hex_66.hex_85.Thm_GlobalTheory_ConjSeries_eventually_summable_of_ne_zero
-- name    : GlobalTheory.ConjSeries.eventually_summable_of_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:34:05.032125+00:00
-- url     : https://prove2.me/theorems/66851e7b-9fbd-5b5e-a27a-50f1b57129a1
-- title:
--   Conj Series: eventually summable of ne zero
-- statement:
--   The Conj Series construction uses the eventually summable of ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TaylorCoeffConjugateSeries.lean#L131-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TaylorCoeffConjugateSeries.lean#L131-L152

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_74.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_MemAnalyticAtZeroOfEventuallyDifferentiableAt
import Definitions.hex_23.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorCoeffConjugateSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory GlobalTheory.ConjSeries
variable {σ : Type*} [Fintype σ] [DecidableEq σ]
omit [DecidableEq σ]

theorem GlobalTheory.ConjSeries.eventually_summable_of_ne_zero {c : (σ →₀ ℕ) → ℂ}
    (hf : Continuous fun z : σ → ℂ => ∑' α : σ →₀ ℕ, c α * ∏ j, z j ^ α j)
    (h0 : (fun z : σ → ℂ => ∑' α : σ →₀ ℕ, c α * ∏ j, z j ^ α j) ≠ 0) :
    ∀ᶠ z in 𝓝 (0 : σ → ℂ), Summable (fun α : σ →₀ ℕ => c α * ∏ j, z j ^ α j) := by sorry

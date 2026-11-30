-- Prove2me | Theorems.hex_d8.hex_48.Thm_GlobalTheory_ConjSeries_hasSum_fderiv_series
-- name    : GlobalTheory.ConjSeries.hasSum_fderiv_series
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:34:14.994625+00:00
-- url     : https://prove2.me/theorems/d84869ba-6bee-5f71-8dac-5b3bce1e8d6d
-- title:
--   Conj Series: has Sum fderiv series
-- statement:
--   The Conj Series construction uses the has Sum fderiv series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TaylorCoeffConjugateSeries.lean#L30-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TaylorCoeffConjugateSeries.lean#L30-L98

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

theorem GlobalTheory.ConjSeries.hasSum_fderiv_series {f : (σ → ℂ) → ℂ} {c : (σ →₀ ℕ) → ℂ} (hf : AnalyticAt ℂ f 0)
    (h : ∀ᶠ z in 𝓝 (0 : σ → ℂ), HasSum (fun α : σ →₀ ℕ => c α * ∏ j, z j ^ α j) (f z)) (i : σ) :
    ∀ᶠ z in 𝓝 (0 : σ → ℂ), HasSum (fun α : σ →₀ ℕ =>
      (c (α + Finsupp.single i 1) * ((α i : ℂ) + 1)) * ∏ j, z j ^ α j)
      (fderiv ℂ f z (Pi.single i 1)) := by sorry

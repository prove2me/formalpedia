-- Prove2me | Theorems.hex_6c.hex_01.Thm_GlobalTheory_GaussPairing_fderiv_gaussMoment_apply
-- name    : GlobalTheory.GaussPairing.fderiv_gaussMoment_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:06:34.625509+00:00
-- url     : https://prove2.me/theorems/6c019e16-7865-5742-aafe-51e461fe1096
-- title:
--   Gauss Pairing: fderiv gauss Moment apply
-- statement:
--   The Gauss Pairing construction uses the fderiv gauss Moment apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GaussianPairingIntegralContDiffNeZeroDiag.lean#L153-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GaussianPairingIntegralContDiffNeZeroDiag.lean#L153-L164

import Mathlib
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GaussianPairingIntegralContDiffNeZeroDiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.GaussPairing
open Metric Filter Topology
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]

theorem GlobalTheory.GaussPairing.fderiv_gaussMoment_apply (ys : List (V →L[ℝ] V →L[ℝ] ℂ)) {B : V →L[ℝ] V →L[ℝ] ℂ}
    (hB : B ∈ negDef) (y : V →L[ℝ] V →L[ℝ] ℂ) :
    fderiv ℝ (gaussMoment μ ys) B y = gaussMoment μ (y :: ys) B := by sorry

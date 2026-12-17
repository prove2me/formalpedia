-- Prove2me | Theorems.hex_82.hex_2e.Thm_GlobalTheory_HSAmp_abs_integral_weight_sub_le_one
-- name    : GlobalTheory.HSAmp.abs_integral_weight_sub_le_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:24:23.700637+00:00
-- url     : https://prove2.me/theorems/822e4250-120e-5d88-a003-f0bc222d3dbe
-- title:
--   HSAmp: abs integral weight sub le one
-- statement:
--   The HSAmp construction uses the abs integral weight sub le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsFinsumIntegralWeightSubLe.lean#L8-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsFinsumIntegralWeightSubLe.lean#L8-L22

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_60.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsFinsumIntegralWeightSubLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory GlobalTheory.HSAmp
open scoped ComplexOrder Matrix
open GlobalTheory GlobalTheory.HSAmp

theorem GlobalTheory.HSAmp.abs_integral_weight_sub_le_one {Y : Type} [MeasurableSpace Y] (μ : Measure Y)
    (B β w : Y → ℝ) (C : ℝ) (hB : Integrable B μ) (hβ : Integrable β μ) (hle : ∀ y, B y ≤ β y)
    (hw : Measurable w) (hC : ∀ y, |w y| ≤ C) :
    |∫ y, w y * B y ∂μ - ∫ y, w y * β y ∂μ| ≤ C * (∫ y, β y ∂μ - ∫ y, B y ∂μ) := by sorry

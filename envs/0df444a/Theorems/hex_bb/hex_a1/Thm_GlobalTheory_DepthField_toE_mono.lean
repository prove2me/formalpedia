-- Prove2me | Theorems.hex_bb.hex_a1.Thm_GlobalTheory_DepthField_toE_mono
-- name    : GlobalTheory.DepthField.toE_mono
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:36:14.202291+00:00
-- url     : https://prove2.me/theorems/bba162a5-ccb4-53d6-b13c-6fdf298f0fbd
-- title:
--   Depth Field: to E mono
-- statement:
--   The Depth Field construction uses the to E mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetFactorDepthInChartIndependentClosedField.lean#L17-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetFactorDepthInChartIndependentClosedField.lean#L17-L17

import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_ba.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsExpEqOfSubstLg
import Definitions.hex_ec.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetFactorDepthInChartIndependentClosedField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DepthField
open MvPowerSeries ReciprocityTheory.PGsh GlobalTheory.FGDepth GlobalTheory.LawLog GlobalTheory.FactorDepth
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)}

theorem GlobalTheory.DepthField.toE_mono {x y : WithTop ℝ} (h : x ≤ y) : toE x ≤ toE y := by sorry

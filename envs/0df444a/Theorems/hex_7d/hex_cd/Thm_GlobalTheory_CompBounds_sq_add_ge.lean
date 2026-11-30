-- Prove2me | Theorems.hex_7d.hex_cd.Thm_GlobalTheory_CompBounds_sq_add_ge
-- name    : GlobalTheory.CompBounds.sq_add_ge
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:02:03.841165+00:00
-- url     : https://prove2.me/theorems/7dcdae70-b81e-590c-a630-56033e856c0f
-- title:
--   Comp Bounds: sq add ge
-- statement:
--   The Comp Bounds construction uses the sq add ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolydiscBoundaryDistanceEstimate.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolydiscBoundaryDistanceEstimate.lean#L15-L21

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_ef.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalSectionSmoothPolydiscStatement
import Definitions.hex_42.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothBoundedGradientOnHalfBallStatement
import Definitions.hex_fc.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormSqGradientIdentityStatement
import Definitions.hex_98.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolydiscBoundaryDistanceEstimate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff
open GlobalTheory GlobalTheory.CompBounds

theorem GlobalTheory.CompBounds.sq_add_ge (x y δ : ℝ) (h0 : 0 < δ) (h1 : δ ≤ 1 / 2) :
    δ * x ^ 2 - 2 * δ * y ^ 2 ≤ (x + y) ^ 2 := by sorry

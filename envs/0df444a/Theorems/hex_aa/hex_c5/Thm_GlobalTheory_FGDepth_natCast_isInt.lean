-- Prove2me | Theorems.hex_aa.hex_c5.Thm_GlobalTheory_FGDepth_natCast_isInt
-- name    : GlobalTheory.FGDepth.natCast_isInt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T21:07:30.994941+00:00
-- url     : https://prove2.me/theorems/aac5a5b4-da4b-46fa-9f4c-8bb40452105b
-- title:
--   FGDepth: nat Cast is Int
-- statement:
--   The FGDepth construction uses the nat Cast is Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupDeterminantPowDepthBounds.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupDeterminantPowDepthBounds.lean#L13-L19

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DepthNonnegIntegralOperatorIntegralVectorsStatement
import Definitions.hex_95.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentialOperatorDepthLeDividedPowerContentStatement
import Definitions.hex_9d.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixVariablesDeterminantPowMonomialShapeStatement
import Definitions.hex_66.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerContentValuationDetPowBoundsStatement
import Definitions.hex_19.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupDeterminantPowDepthBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.FGDepth

theorem GlobalTheory.FGDepth.natCast_isInt {C : Type} [Field C] (v : AddValuation C (WithTop ℝ)) (n : ℕ) :
    0 ≤ v (n : C) := by sorry

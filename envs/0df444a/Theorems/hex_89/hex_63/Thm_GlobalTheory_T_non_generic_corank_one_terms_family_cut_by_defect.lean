-- Prove2me | Theorems.hex_89.hex_63.Thm_GlobalTheory_T_non_generic_corank_one_terms_family_cut_by_defect
-- name    : GlobalTheory.T.non_generic_corank_one_terms_family_cut_by_defect
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:42:02.340403+00:00
-- url     : https://prove2.me/theorems/8963d9c6-ade2-5b44-899e-c834bb9189ca
-- title:
--   T: non generic corank one terms family cut by defect
-- statement:
--   The T construction uses the non generic corank one terms family cut by defect property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NonGenericCorankOneTermsFamilyCutByDefectStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NonGenericCorankOneTermsFamilyCutByDefectStatement.lean#L8-L9

import Mathlib
import Definitions.hex_63.hex_42.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NonGenericCorankOneTermsFamilyCutByDefect
import Definitions.hex_a0.hex_03.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_FamilyGroupSumFactorsWeightAmplitude
import Definitions.hex_3d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NonGenericCorankOneTermsFamilyCutByDefectStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.SnFam
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.non_generic_corank_one_terms_family_cut_by_defect : GlobalTheory.SnFam.FamNG := by sorry

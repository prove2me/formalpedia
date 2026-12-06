-- Prove2me | Theorems.hex_93.hex_c8.Thm_GlobalTheory_SnFam_famNG_holds
-- name    : GlobalTheory.SnFam.famNG_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T10:59:26.84613+00:00
-- url     : https://prove2.me/theorems/93c8f329-c2da-5716-829c-cb7ffdc27afe
-- title:
--   Sn Fam: fam NG holds
-- statement:
--   The Sn Fam construction uses the fam NG holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NonGenericCorankOneTermsFamilyCutByDefect.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NonGenericCorankOneTermsFamilyCutByDefect.lean#L16-L20

import Mathlib
import Definitions.hex_a0.hex_03.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_FamilyGroupSumFactorsWeightAmplitude
import Definitions.hex_12.hex_39.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NonGenericTermClassesEqRowsInDoubleCosetStatement
import Definitions.hex_2d.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NonGenericFamilyClassesDetermineRows
import Definitions.hex_63.hex_42.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NonGenericCorankOneTermsFamilyCutByDefect
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.SnFam
open GlobalTheory GlobalTheory.SnFam
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.SnFam.famNG_holds : FamNG := by sorry

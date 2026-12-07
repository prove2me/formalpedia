-- Prove2me | Theorems.hex_da.hex_3c.Thm_GlobalTheory_SnFam_existFam
-- name    : GlobalTheory.SnFam.existFam
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:02:36.306927+00:00
-- url     : https://prove2.me/theorems/da3cd659-a61d-56ec-8592-b88a6b8a7cac
-- title:
--   Sn Fam: exist Fam
-- statement:
--   The Sn Fam construction uses the exist Fam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FamilyLocalObjectsExistAtTermsProof.lean#L17-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FamilyLocalObjectsExistAtTermsProof.lean#L17-L30

import Mathlib
import Definitions.hex_a0.hex_03.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_FamilyGroupSumFactorsWeightAmplitude
import Definitions.hex_d8.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsLocalObjectFamilyClassesDetermineRowsStatement
import Definitions.hex_e5.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NonGenericFamilyClassesDetermineRowsStatement
import Definitions.hex_68.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FamilyLocalObjectsExistAtTermsProof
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
  Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc Formalism.L2.SG.NGLocModel Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic
  Formalism.L2.SG.FamDefs Formalism.MainNotions.S.LocNG
open GlobalTheory GlobalTheory.SnFam
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.SnFam.existFam : ExistFam := by sorry

-- Prove2me | Theorems.hex_5b.hex_b4.Thm_P2M_GlobalTheory_T_trace_lower_bound_all_members__deeac6d7b1de
-- name    : P2M_GlobalTheory_T_trace_lower_bound_all_members__deeac6d7b1de
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:57:08.123562+00:00
-- url     : https://prove2.me/theorems/5bb442a0-66d6-5cb1-83c1-b2ad857dc423
-- title:
--   P2 M Global Theory T trace lower bound all members  deeac6d7b1de: P2 M Global Theory T trace lower bound all members  deeac6d7b1de
-- statement:
--   The P2 M Global Theory T trace lower bound all members  deeac6d7b1de construction uses the P2 M Global Theory T trace lower bound all members  deeac6d7b1de property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/LevelPrimeLowerAtPointsStatement.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/LevelPrimeLowerAtPointsStatement.lean#L15-L16

import Definitions.hex_4c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TraceLowerBoundAllMembersStatement
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_a3.hex_31.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CoreAltAltBis
import Definitions.hex_01.hex_11.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ColumnChoiceWithTies
import Definitions.hex_29.hex_2c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_TwistedBundle
import Definitions.hex_f4.hex_19.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_LevelPrimeLowerAtPoints
import Definitions.hex_6f.hex_50.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_IsRecTOfIsRec
import Definitions.hex_1a.hex_1c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_LevelPrimeLowerAtPointsStatement
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Fc GlobalTheory.MiS GlobalTheory.Fam
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_trace_lower_bound_all_members__deeac6d7b1de : ∀ (hL : _root_.UpperTheory.Zero.LLC.RecTExists) (p : _root_.GlobalTheory.Mem.Top.Bl.Parameters hL), GlobalTheory.Fc.RowE (Bl.IsGoodE p.s) (_root_.GlobalTheory.Mem.Top.Bl.BundleLinkage p) (fun _ D O _ _ => ∀ u : D.what₂.Word, O.L.sc.b ^ ((1 / 2 : ℝ) * (D.R.m : ℝ)) ≤ Formalism.MainNotions.S.Tr D u) := by sorry

alias «GlobalTheory».«T».«trace_lower_bound_all_members'» := P2M_GlobalTheory_T_trace_lower_bound_all_members__deeac6d7b1de

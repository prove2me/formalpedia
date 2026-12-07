-- Prove2me | Theorems.hex_4b.hex_26.Thm_GlobalTheory_JumpSets_stmtJ_holds_alt
-- name    : GlobalTheory.JumpSets.stmtJ_holds_alt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:47:50.124483+00:00
-- url     : https://prove2.me/theorems/4b26a205-47a5-51d1-9ae7-c4356b951155
-- title:
--   Jump Sets: stmt J holds alt
-- statement:
--   The Jump Sets construction uses the stmt J holds alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/StmtJHolds.lean#L57-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/StmtJHolds.lean#L57-L66

import Definitions.hex_cb.hex_61.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JumpSetDistinctOfRealPlaceFacts
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_9e.hex_36.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_DeRhamFamilyAway
import Definitions.hex_82.hex_39.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_JumpLemmaAOfAdmissible
import Definitions.hex_05.hex_58.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_StmtJHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open GlobalTheory GlobalTheory.JumpSets
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.AdmissibleParameterJ

theorem GlobalTheory.JumpSets.stmtJ_holds_alt (D : D7) : _root_.Formalism.MainNotions.AdmissibleParameterJ.JumpClosed D := by sorry

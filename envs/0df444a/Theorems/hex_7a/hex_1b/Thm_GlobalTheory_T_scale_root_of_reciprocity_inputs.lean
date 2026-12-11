-- Prove2me | Theorems.hex_7a.hex_1b.Thm_GlobalTheory_T_scale_root_of_reciprocity_inputs
-- name    : GlobalTheory.T.scale_root_of_reciprocity_inputs
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T21:55:43.011555+00:00
-- url     : https://prove2.me/theorems/7a1bb4f5-4505-586c-8128-90e4c9693f7e
-- title:
--   T: scale root of reciprocity inputs
-- statement:
--   The T construction uses the scale root of reciprocity inputs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/ScaleRootOfPrintStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/ScaleRootOfPrintStatement.lean#L11-L12

import Definitions.hex_5b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaleRootOfPrintStatement
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_ad.hex_80.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ScaleRootAltBis
import Definitions.hex_d5.hex_9d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ScaleRootOfPrint
import Definitions.hex_25.hex_c3.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ScaleRootOfPrintStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.BigOn.Exp
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.scale_root_of_reciprocity_inputs : GlobalTheory.Published.CuspRapidDecay → GlobalTheory.Published.GlobalArtinReciprocity → GlobalTheory.Published.RayClassFieldSt → GlobalTheory.SerStd.SeriesRatS → _root_.GlobalTheory.BigOn.Exp.ScaleRootAltBis := by sorry

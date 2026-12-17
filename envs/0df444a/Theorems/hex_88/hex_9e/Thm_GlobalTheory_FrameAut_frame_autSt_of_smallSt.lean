-- Prove2me | Theorems.hex_88.hex_9e.Thm_GlobalTheory_FrameAut_frame_autSt_of_smallSt
-- name    : GlobalTheory.FrameAut.frame_autSt_of_smallSt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:37:27.131485+00:00
-- url     : https://prove2.me/theorems/889ec338-68ab-53f5-bc24-0c925a8b5826
-- title:
--   Frame Aut: frame aut St of small St
-- statement:
--   The Frame Aut construction uses the frame aut St of small St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/AutStOfSmallSt.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/AutStOfSmallSt.lean#L10-L11

import Definitions.hex_80.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallEstimateImpliesFrameAutomorphy
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_dd.hex_56.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_SmallnessCondition
import Definitions.hex_b8.hex_d8.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_AutSt
import Definitions.hex_a0.hex_02.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_AutAtOfStatement
import Definitions.hex_aa.hex_ee.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_AutStOfSmallSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000

theorem GlobalTheory.FrameAut.frame_autSt_of_smallSt : _root_.GlobalTheory.ExpTie.SmallnessCondition → _root_.GlobalTheory.FrameAut.AutStAlt := by sorry

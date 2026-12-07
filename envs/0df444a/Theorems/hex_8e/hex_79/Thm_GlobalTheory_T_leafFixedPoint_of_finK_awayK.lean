-- Prove2me | Theorems.hex_8e.hex_79.Thm_GlobalTheory_T_leafFixedPoint_of_finK_awayK
-- name    : GlobalTheory.T.leafFixedPoint_of_finK_awayK
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T19:06:27.862937+00:00
-- url     : https://prove2.me/theorems/8e795edd-eca6-5916-a1d0-651f5a7803f9
-- title:
--   T: leaf Fixed Point of fin K away K
-- statement:
--   The T construction uses the leaf Fixed Point of fin K away K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/LeafFixedPointOfFinKAwayKStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/LeafFixedPointOfFinKAwayKStatement.lean#L12-L13

import Definitions.hex_d9.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAndAwayFormulaStatement
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_45.hex_b1.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_SettingAtPoint
import Definitions.hex_e0.hex_83.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_LeafInfinitePlaceBound
import Definitions.hex_f0.hex_bc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_LeafFixedPointOfFinKAwayK
import Definitions.hex_fe.hex_a8.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_LeafFixedPointOfFinKAwayKStatement
import Theorems.hex_a9.hex_0e.Thm_GlobalTheory_Adopt_leafFixedPoint_of_finK_awayK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open GlobalTheory.BigTop GlobalTheory.BigTop.Fun GlobalTheory.SumSize
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.leafFixedPoint_of_finK_awayK : _root_.GlobalTheory.BigTop.Fun.SettingAtPoint → FinK → AwayK → _root_.GlobalTheory.BigTop.Fun.LeafFixedPoint @Comparison₂ := by sorry

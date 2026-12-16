-- Prove2me | Theorems.hex_4a.hex_8f.Thm_GlobalTheory_T_lowAt
-- name    : GlobalTheory.T.lowAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:47:45.091642+00:00
-- url     : https://prove2.me/theorems/4a8ffec4-2665-53e9-a98e-271755e9ce59
-- title:
--   T: low At
-- statement:
--   The T construction uses the low At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/LowAtHoldsStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/LowAtHoldsStatement.lean#L11-L12

import Definitions.hex_e5.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowWeightStatementStatement
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_4e.hex_76.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_RowAtOfRatStep
import Definitions.hex_39.hex_f8.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_LowAtHolds
import Definitions.hex_c5.hex_c4.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_LowAtHoldsStatement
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

theorem GlobalTheory.T.lowAt : _root_.GlobalTheory.BigOn.Exp.LowerBoundAtPlace := by sorry

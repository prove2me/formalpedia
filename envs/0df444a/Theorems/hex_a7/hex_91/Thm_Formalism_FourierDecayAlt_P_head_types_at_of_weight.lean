-- Prove2me | Theorems.hex_a7.hex_91.Thm_Formalism_FourierDecayAlt_P_head_types_at_of_weight
-- name    : Formalism.FourierDecayAlt.P.head_types_at_of_weight
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T17:02:55.134782+00:00
-- url     : https://prove2.me/theorems/a7917e86-ba24-5262-a13a-25bdb2a38336
-- title:
--   P: head types at of weight
-- statement:
--   The P construction uses the head types at of weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HeadTypesAtOfWeight.lean#L88-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HeadTypesAtOfWeight.lean#L88-L91

import Definitions.hex_2c.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DetCornerMatrixLevelZero
import Definitions.hex_63.hex_ed.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CastVMulVecLift
import Definitions.hex_e7.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentLevelZeroEqOne
import Definitions.hex_fc.hex_76.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadTypesAtOfWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Topx1
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P

theorem Formalism.FourierDecayAlt.P.head_types_at_of_weight : PBI.HeadWeightAt → PBI.HeadTypesAt := by sorry

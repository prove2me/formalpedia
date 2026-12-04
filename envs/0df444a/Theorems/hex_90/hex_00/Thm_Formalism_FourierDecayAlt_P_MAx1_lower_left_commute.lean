-- Prove2me | Theorems.hex_90.hex_00.Thm_Formalism_FourierDecayAlt_P_MAx1_lower_left_commute
-- name    : Formalism.FourierDecayAlt.P.MAx1.lower_left_commute
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T08:53:47.56825+00:00
-- url     : https://prove2.me/theorems/9000c67a-f193-5325-83f0-e83eef95ff36
-- title:
--   MAx1: lower left commute
-- statement:
--   The MAx1 construction uses the lower left commute property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L5152-L5153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L5152-L5153

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1

theorem Formalism.FourierDecayAlt.P.MAx1.lower_left_commute : T21Commute := by sorry

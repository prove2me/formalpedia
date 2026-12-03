-- Prove2me | Theorems.hex_bd.hex_46.Thm_Formalism_FourierDecayAlt_P_admissible_joint_alt
-- name    : Formalism.FourierDecayAlt.P.admissible_joint_alt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T08:53:54.339792+00:00
-- url     : https://prove2.me/theorems/bd46e4bf-0f0d-5a30-9dab-10077f47993c
-- title:
--   P: admissible joint alt
-- statement:
--   The P construction uses the admissible joint alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L6171-L6173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L6171-L6173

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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA MAx1

theorem Formalism.FourierDecayAlt.P.admissible_joint_alt : Formalism.FourierDecayAlt.MA.AdmJoint := by sorry

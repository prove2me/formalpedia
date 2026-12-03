-- Prove2me | Theorems.hex_c0.hex_b5.Thm_Formalism_FourierDecayAlt_P_model_frame_analytic_of_parts
-- name    : Formalism.FourierDecayAlt.P.model_frame_analytic_of_parts
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T08:53:48.124972+00:00
-- url     : https://prove2.me/theorems/c0b53e4d-8226-54c9-9317-73dcb62b1aa1
-- title:
--   P: model frame analytic of parts
-- statement:
--   The P construction uses the model frame analytic of parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L6195-L6198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L6195-L6198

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

theorem Formalism.FourierDecayAlt.P.model_frame_analytic_of_parts : Formalism.FourierDecayAlt.MA.ModelFrameAnOfParts := by sorry

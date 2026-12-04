-- Prove2me | Theorems.hex_87.hex_23.Thm_Formalism_FourierDecayAlt_P_start_admissible
-- name    : Formalism.FourierDecayAlt.P.start_admissible
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T08:15:38.580342+00:00
-- url     : https://prove2.me/theorems/87239bc2-62d6-5bee-9eb7-cfb047cd1181
-- title:
--   P: start admissible
-- statement:
--   The P construction uses the start admissible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L6160-L6163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L6160-L6163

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

theorem Formalism.FourierDecayAlt.P.start_admissible : Formalism.FourierDecayAlt.MA.StartOKD := by sorry

-- Prove2me | Theorems.hex_a1.hex_d7.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_splitUT
-- name    : Formalism.FourierDecayAlt.P.StabilizerDisintegration.splitUT
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:16:46.691267+00:00
-- url     : https://prove2.me/theorems/a1d79ed7-0cd5-5117-ba12-600d2cf8bbad
-- title:
--   Stabilizer Disintegration: split UT
-- statement:
--   The Stabilizer Disintegration construction uses the split UT property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SubMulRight.lean#L444-L444
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SubMulRight.lean#L444-L444

import Definitions.hex_b3.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsHaarStabilizer
import Definitions.hex_6c.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InverseSplitting
import Definitions.hex_e2.hex_7f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SubMulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration

theorem Formalism.FourierDecayAlt.P.StabilizerDisintegration.splitUT : SplitUT := by sorry

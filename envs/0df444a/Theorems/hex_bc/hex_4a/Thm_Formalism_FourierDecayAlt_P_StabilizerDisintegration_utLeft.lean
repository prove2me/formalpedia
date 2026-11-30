-- Prove2me | Theorems.hex_bc.hex_4a.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_utLeft
-- name    : Formalism.FourierDecayAlt.P.StabilizerDisintegration.utLeft
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:16:40.469975+00:00
-- url     : https://prove2.me/theorems/bc4a4902-02b8-5fa9-b504-3e94ed18898c
-- title:
--   Stabilizer Disintegration: ut Left
-- statement:
--   The Stabilizer Disintegration construction uses the ut Left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SubMulRight.lean#L443-L443
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SubMulRight.lean#L443-L443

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

theorem Formalism.FourierDecayAlt.P.StabilizerDisintegration.utLeft : UTLeft := by sorry

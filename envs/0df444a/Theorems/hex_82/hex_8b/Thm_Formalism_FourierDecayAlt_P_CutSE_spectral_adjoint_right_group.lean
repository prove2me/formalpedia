-- Prove2me | Theorems.hex_82.hex_8b.Thm_Formalism_FourierDecayAlt_P_CutSE_spectral_adjoint_right_group
-- name    : Formalism.FourierDecayAlt.P.CutSE.spectral_adjoint_right_group
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:57:04.481855+00:00
-- url     : https://prove2.me/theorems/828b8da0-f6c8-5a4e-aea6-d5705b85ca9f
-- title:
--   Cut SE: spectral adjoint right group
-- statement:
--   The Cut SE construction uses the spectral adjoint right group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSOpRGrpFinal.lean#L7-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSOpRGrpFinal.lean#L7-L7

import Definitions.hex_56.hex_3e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSNicePoly
import Definitions.hex_6a.hex_6b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSOpRGrpFinal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE

theorem Formalism.FourierDecayAlt.P.CutSE.spectral_adjoint_right_group : RDSOpRvGrp := by sorry

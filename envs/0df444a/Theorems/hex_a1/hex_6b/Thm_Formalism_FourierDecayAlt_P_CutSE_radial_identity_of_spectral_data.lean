-- Prove2me | Theorems.hex_a1.hex_6b.Thm_Formalism_FourierDecayAlt_P_CutSE_radial_identity_of_spectral_data
-- name    : Formalism.FourierDecayAlt.P.CutSE.radial_identity_of_spectral_data
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:39:28.358666+00:00
-- url     : https://prove2.me/theorems/a16b5ff2-b8ff-5a23-8b7a-e11af2a60404
-- title:
--   Cut SE: radial identity of spectral data
-- statement:
--   The Cut SE construction uses the radial identity of spectral data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadialIdentityOfSpectralData.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadialIdentityOfSpectralData.lean#L18-L23

import Definitions.hex_32.hex_67.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialIdentityOfQuadratic
import Definitions.hex_9e.hex_78.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SiteZeroMatrixEntry
import Definitions.hex_5a.hex_e9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDStartCoord
import Definitions.hex_f7.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDWaveRad
import Definitions.hex_5a.hex_e7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDResRad
import Definitions.hex_47.hex_29.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDWaveFF
import Definitions.hex_51.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDOpFF
import Definitions.hex_a3.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDGqRes
import Definitions.hex_2a.hex_04.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDJNice
import Definitions.hex_a2.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialWaveOrbital
import Definitions.hex_af.hex_3f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialOperatorLocality
import Definitions.hex_50.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocToolsTheta
import Definitions.hex_60.hex_19.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableAdjComm
import Definitions.hex_68.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermMulVecMulVec
import Definitions.hex_5c.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialIdentityOfSpectralData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE

theorem Formalism.FourierDecayAlt.P.CutSE.radial_identity_of_spectral_data : RDRadIdOfSpec := by sorry

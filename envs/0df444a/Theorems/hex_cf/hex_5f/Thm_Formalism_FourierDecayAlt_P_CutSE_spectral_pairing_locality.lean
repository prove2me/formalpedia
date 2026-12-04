-- Prove2me | Theorems.hex_cf.hex_5f.Thm_Formalism_FourierDecayAlt_P_CutSE_spectral_pairing_locality
-- name    : Formalism.FourierDecayAlt.P.CutSE.spectral_pairing_locality
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:36:01.346227+00:00
-- url     : https://prove2.me/theorems/cf5f9ace-1379-5736-9442-5b1b15aaa0a6
-- title:
--   Cut SE: spectral pairing locality
-- statement:
--   The Cut SE construction uses the spectral pairing locality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSPLoc.lean#L6-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSPLoc.lean#L6-L10

import Definitions.hex_76.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSPair
import Definitions.hex_51.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocOpAdj
import Definitions.hex_06.hex_76.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSPLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE

theorem Formalism.FourierDecayAlt.P.CutSE.spectral_pairing_locality : RDSPLoc := by sorry

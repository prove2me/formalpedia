-- Prove2me | Theorems.hex_49.hex_13.Thm_Formalism_FourierDecayAlt_P_CutSE_rDIdentSpec_of_R
-- name    : Formalism.FourierDecayAlt.P.CutSE.rDIdentSpec_of_R
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T21:19:41.662782+00:00
-- url     : https://prove2.me/theorems/4913464d-7b2e-5a8c-b129-ff7dce853cc5
-- title:
--   Cut SE: r DIdent Spec of R
-- statement:
--   The Cut SE construction uses the r DIdent Spec of R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSETopR.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSETopR.lean#L11-L12

import Definitions.hex_16.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDIdentSpecAsm
import Definitions.hex_bd.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSOpADone
import Definitions.hex_df.hex_8f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSPAdj
import Definitions.hex_37.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSQQAdj
import Definitions.hex_dd.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSXiTest
import Definitions.hex_d9.hex_3e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSPairDone
import Definitions.hex_b3.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSE_TopSpec
import Definitions.hex_9c.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSETopR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE

theorem Formalism.FourierDecayAlt.P.CutSE.rDIdentSpec_of_R (hR : RDSOpR) (hRv : RDSOpRv) : RDIdentSpec := by sorry

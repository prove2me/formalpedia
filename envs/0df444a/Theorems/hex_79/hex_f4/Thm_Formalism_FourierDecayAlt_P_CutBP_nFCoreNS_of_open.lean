-- Prove2me | Theorems.hex_79.hex_f4.Thm_Formalism_FourierDecayAlt_P_CutBP_nFCoreNS_of_open
-- name    : Formalism.FourierDecayAlt.P.CutBP.nFCoreNS_of_open
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:40:44.149906+00:00
-- url     : https://prove2.me/theorems/79f43cba-d1b6-5d9a-8d7a-3a0d741434e7
-- title:
--   Cut BP: n FCore NS of open
-- statement:
--   The Cut BP construction uses the n FCore NS of open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFCoreNS.lean#L305-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFCoreNS.lean#L305-L306

import Definitions.hex_42.hex_cb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFCoreN
import Definitions.hex_59.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFHatProdKBStmt
import Definitions.hex_a5.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFCoreNS
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutBP.nFCoreNS_of_open (hL : NFLeibV) (hT : NFTieHatS) (hH : NFHatProdKBS) : NFCoreNS := by sorry

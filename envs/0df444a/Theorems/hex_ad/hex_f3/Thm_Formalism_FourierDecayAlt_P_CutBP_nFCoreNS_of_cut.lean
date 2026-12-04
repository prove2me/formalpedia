-- Prove2me | Theorems.hex_ad.hex_f3.Thm_Formalism_FourierDecayAlt_P_CutBP_nFCoreNS_of_cut
-- name    : Formalism.FourierDecayAlt.P.CutBP.nFCoreNS_of_cut
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:40:57.354792+00:00
-- url     : https://prove2.me/theorems/adf3787b-7cf6-526c-8d97-f86ca77d765e
-- title:
--   Cut BP: n FCore NS of cut
-- statement:
--   The Cut BP construction uses the n FCore NS of cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFCoreNS.lean#L53-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFCoreNS.lean#L53-L303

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

theorem Formalism.FourierDecayAlt.P.CutBP.nFCoreNS_of_cut (hL : NFLeibV) (hT : NFTieHatS) (hH : NFHatProdKBS) (hN : NFTrNormKB) (hM : NFOpOKMulG) :
    NFCoreNS := by sorry

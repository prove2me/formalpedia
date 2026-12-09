-- Prove2me | Theorems.hex_7a.hex_01.Thm_PPSLattice_pps_seprf_endpoint_negligible
-- name    : PPSLattice.pps_seprf_endpoint_negligible
-- status  : Proved
-- author  : @studer
-- created : 2026-12-09T01:53:44.182729+00:00
-- url     : https://prove2.me/theorems/7a01cda6-3753-5a7a-b9c9-c3b62e55a313
-- title:
--   Native SEPRF key-substitution reduction for the adaptive PPS hybrids
-- statement:
--   In either PPS security experiment and either branch of the challenge ciphertext law, replacing the ordinary SEPRF key by the equivocated key changes the acceptance probability negligibly for every valid PPS adversary.
-- source:
--   Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, Theorems 4.13 and 4.26, the initial and final SEPRF key substitutions.

import Definitions.hex_99.hex_a1.Def_PPSLattice_ComputationalHybridEndpoints
import Definitions.hex_ae.hex_34.Def_PPSLattice_FigCompilerValid
import Definitions.hex_25.hex_85.Def_PPSLattice_HomEval_Efficient
import Definitions.hex_a0.hex_77.Def_PPSLattice_SEPRF_Efficient
import Definitions.hex_ea.hex_c0.Def_PPSLattice_SEPRF_IsSEPRF
import Definitions.hex_1c.hex_60.Def_PPSLattice_Garb_Efficient
import Definitions.hex_40.hex_ff.Def_PPSLattice_Garb_IsBlindGarb
open QAlgorithms.Complexity PPSLattice
set_option autoImplicit false

theorem PPSLattice.pps_seprf_endpoint_negligible (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hC : FigCompilerValid K sC)
    (H : HomEval) (hH : H.Efficient) (F : SEPRF) (hFE : F.Efficient) (hF : F.IsSEPRF)
    (G : Garb) (hGE : G.Efficient) (hG : G.IsBlindGarb)
    (payload secret : Bool) (A : RestrictedDec.Adversary) (hA : A.Valid) :
    NoisyOWMPC.Negligible fun lam =>
      |((ppsKeyChallengeGame P K sC H F G payload secret A lam (equivocatedKeyLaw F lam)) true).toReal -
        ((ppsKeyChallengeGame P K sC H F G payload secret A lam (fun width _ => F.setup lam width)) true).toReal| := by sorry

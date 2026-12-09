-- Prove2me | Theorems.hex_ae.hex_e1.Thm_PPSLattice_FiniteCoins_pps_hybrid34_negligible
-- name    : PPSLattice.FiniteCoins.pps_hybrid34_negligible
-- status  : Proved
-- author  : @studer
-- created : 2026-12-09T01:48:40.169185+00:00
-- url     : https://prove2.me/theorems/aee199bd-644f-5223-95d7-7d5378c88d15
-- title:
--   Native blind-garbling security reduction for PPS Hybrid 3 to Hybrid 4
-- statement:
--   For any valid PPS adversary, replacing challenge circuit garbling with the blind garbling simulator changes the acceptance probability negligibly. This applies in both the mode indistinguishability and payload hiding experiments.
-- source:
--   Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, Hybrids 3–4.

import Definitions.hex_99.hex_a1.Def_PPSLattice_ComputationalHybridEndpoints
import Definitions.hex_25.hex_85.Def_PPSLattice_HomEval_Efficient
import Definitions.hex_ae.hex_34.Def_PPSLattice_FigCompilerValid
import Definitions.hex_a0.hex_77.Def_PPSLattice_SEPRF_Efficient
import Definitions.hex_1c.hex_60.Def_PPSLattice_Garb_Efficient
import Definitions.hex_40.hex_ff.Def_PPSLattice_Garb_IsBlindGarb
open QAlgorithms.Complexity PPSLattice
set_option autoImplicit false

theorem PPSLattice.FiniteCoins.pps_hybrid34_negligible (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (H : HomEval) (hH : H.Efficient) (F : SEPRF) (hF : F.Efficient) (G : Garb)
    (hGE : G.Efficient) (hG : G.IsBlindGarb)
    (payload : Bool) (A : RestrictedDec.Adversary) (hA : A.Valid) :
    NoisyOWMPC.Negligible fun lam =>
      |((ppsHybrid34 P K sC H F G payload false A lam) true).toReal -
        ((ppsHybrid34 P K sC H F G payload true A lam) true).toReal| := by sorry

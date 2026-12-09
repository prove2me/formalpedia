-- Prove2me | Theorems.hex_97.hex_f2.Thm_PPSLattice_FiniteCoins_rawActualFiniteGames_negligible_gap
-- name    : PPSLattice.FiniteCoins.rawActualFiniteGames_negligible_gap
-- status  : Proved
-- author  : @studer
-- created : 2026-12-09T01:02:12.94497+00:00
-- url     : https://prove2.me/theorems/97f2d311-c45e-5cb6-8fc4-345c6c7f3d0d
-- title:
--   Negligible success-probability change for the two actual finite PPS games
-- statement:
--   The two exact adaptive PPS games differ negligibly between the actual raw finite implementation and its raw ideal counterpart, for every adversary. The theorem covers both challenge flags.
-- source:
--   Definition 4.1, Construction 4.6 and Corollary 4.30 of Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices.

import Definitions.hex_e6.hex_e7.Def_PPSLattice_TotalFiniteConstruction46
import Definitions.hex_40.hex_b3.Def_PPSLattice_RawCipherRecode
import Definitions.hex_3f.hex_04.Def_PPSLattice_EventApprox
import Definitions.hex_92.hex_4a.Def_PPSLattice_ppsGame
import Definitions.hex_df.hex_91.Def_PPSLattice_Params_Valid
import Definitions.hex_5d.hex_3f.Def_NoisyOWMPC_Negligible
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Theorems.hex_1d.hex_08.Thm_PPSLattice_PolyTimeOn_outputLength_le_pow_of_inputLength_le_pow
import Theorems.hex_d3.hex_79.Thm_PPSLattice_FiniteCoins_construction46FiniteSkEnc_eventApprox
import Theorems.hex_5b.hex_94.Thm_PPSLattice_FiniteCoins_pmf_acceptance_coins_modulo_le
open QAlgorithms.Complexity
open scoped ENNReal
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

theorem rawActualFiniteGames_negligible_gap (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ)
    (H : HomEval) (F : SEPRF) (G : Garb) (A : RestrictedDec.Adversary)
    (hGuard : ∀ lam N, 1 ≤ lam → 1 ≤ N → 4*P.B lam N+3 < P.q lam N) (payload : Bool) :
    NoisyOWMPC.Negligible (fun lam =>
      |((ppsGame payload (rawCipherRecode (totalFiniteConstruction46 P K sC H F G)) A lam) true).toReal -
        ((ppsGame payload (rawCipherRecode (construction46 P K sC H F G)) A lam) true).toReal|) := by sorry

end PPSLattice.FiniteCoins

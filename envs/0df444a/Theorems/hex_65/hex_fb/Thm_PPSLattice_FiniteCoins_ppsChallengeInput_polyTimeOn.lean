-- Prove2me | Theorems.hex_65.hex_fb.Thm_PPSLattice_FiniteCoins_ppsChallengeInput_polyTimeOn
-- name    : PPSLattice.FiniteCoins.ppsChallengeInput_polyTimeOn
-- status  : Proved
-- author  : @studer
-- created : 2026-12-09T01:34:59.994295+00:00
-- url     : https://prove2.me/theorems/65fbb29f-2161-5cf4-a953-f35b3e17e096
-- title:
--   Polynomial-time computation of the exact PPS garbling challenge input
-- statement:
--   Before the garbling oracle is called, the exact homomorphic evaluation input for the challenge can be computed in polynomial time from the parameter, population, CRS, and requested recipient set. The computation does not receive the garbling key.
-- source:
--   Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, Construction 4.6 and Hybrid 4.

import Definitions.hex_f7.hex_b2.Def_PPSLattice_encSet
import Definitions.hex_99.hex_a1.Def_PPSLattice_ComputationalHybridEndpoints
import Definitions.hex_25.hex_85.Def_PPSLattice_HomEval_Efficient
import Definitions.hex_df.hex_91.Def_PPSLattice_Params_Valid
open QAlgorithms.Complexity
set_option autoImplicit false

open PPSLattice

theorem PPSLattice.FiniteCoins.ppsChallengeInput_polyTimeOn (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ)
    (H : HomEval) (hHE : H.Efficient) (F : SEPRF) :
    PolyTimeOn
      (fun a : {v : ℕ × ℕ × Str × Finset ℕ // 1 ≤ v.2.1} =>
        BeyondDS.tup [encNat a.val.1,encBin a.val.2.1,a.val.2.2.1,encSet a.val.2.2.2])
      (fun a => ppsChallengeInput P H a.val.1 a.val.2.1 a.val.2.2.1 a.val.2.2.2) := by sorry

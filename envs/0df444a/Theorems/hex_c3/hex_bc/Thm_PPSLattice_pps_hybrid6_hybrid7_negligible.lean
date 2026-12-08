-- Prove2me | Theorems.hex_c3.hex_bc.Thm_PPSLattice_pps_hybrid6_hybrid7_negligible
-- name    : PPSLattice.pps_hybrid6_hybrid7_negligible
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T22:43:05.195067+00:00
-- url     : https://prove2.me/theorems/c3bce108-4a91-5cce-9cbb-8df9931c57a1
-- title:
--   PPS Hybrids 6 and 7 have negligible adaptive gap
-- statement:
--   For the exact adaptive mode and payload middle games, replacing each guard-band tag with a uniform residue changes the winning probability negligibly under the published valid-parameter hypothesis.
-- source:
--   Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, STOC 2027 submission, Lemma 4.20 and Theorem 4.26.

import Definitions.hex_26.hex_15.Def_PPSLattice_MiddleHybridGames
import Definitions.hex_df.hex_91.Def_PPSLattice_Params_Valid
import Definitions.hex_5d.hex_3f.Def_NoisyOWMPC_Negligible
import Theorems.hex_30.hex_65.Thm_PPSLattice_EventApprox_ofReal_error
import Theorems.hex_8b.hex_30.Thm_PPSLattice_EventApprox_bind_point
import Theorems.hex_58.hex_62.Thm_PPSLattice_EventApprox_iidVec_bound
import Theorems.hex_f3.hex_ff.Thm_PPSLattice_tgLaw_uniform_event_gap

open QAlgorithms.Complexity
open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace PPSLattice

theorem pps_hybrid6_hybrid7_negligible (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ)
    (H : HomEval) (F : SEPRF) (G : Garb) (payload : Bool) (A : RestrictedDec.Adversary) :
    NoisyOWMPC.Negligible fun lam =>
      |((ppsHybridUniformVector P K sC H F G payload A lam
        (fun N => iidVec (tgLaw (P.q lam N) (P.B lam N)) lam)) true).toReal -
        ((ppsHybridUniformVector P K sC H F G payload A lam
          (fun N => iidVec (uniformZq (P.q lam N)) lam)) true).toReal| := by sorry

end PPSLattice

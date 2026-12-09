-- Prove2me | Theorems.hex_75.hex_86.Thm_PPSLattice_pps_hybrid7_hybrid8
-- name    : PPSLattice.pps_hybrid7_hybrid8
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T23:00:03.485111+00:00
-- url     : https://prove2.me/theorems/7586b6c3-3999-5244-99ee-9f3dc79e7c4e
-- title:
--   Exact mode and negligible payload transitions from Hybrid 7 to 8
-- statement:
--   For a valid parameter family, the full adaptive mode hybrids 7 and 8 have identical output laws, and the corresponding full adaptive payload hybrids have negligible difference in acceptance.
-- source:
--   Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, STOC 2027 submission. Lemmas 4.21 and 4.29.

import Definitions.hex_34.hex_84.Def_PPSLattice_FourBlockHybridOutput
import Definitions.hex_df.hex_91.Def_PPSLattice_Params_Valid
import Definitions.hex_5d.hex_3f.Def_NoisyOWMPC_Negligible
import Theorems.hex_44.hex_7b.Thm_PPSLattice_round2_uniform_bias
import Theorems.hex_30.hex_65.Thm_PPSLattice_EventApprox_ofReal_error
import Theorems.hex_8b.hex_30.Thm_PPSLattice_EventApprox_bind_point
import Theorems.hex_58.hex_62.Thm_PPSLattice_EventApprox_iidVec_bound
import Definitions.hex_91.hex_1f.Def_BeyondDS_tup

open QAlgorithms.Complexity
open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace PPSLattice

theorem pps_hybrid7_hybrid8 (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ)
    (H : HomEval) (F : SEPRF) (G : Garb) (A : RestrictedDec.Adversary) :
    (∀ lam,
      ppsHybridUniformVector P K sC H F G false A lam
        (fun N => iidVec (uniformZq (P.q lam N)) lam) =
      ppsMiddleHybrid P K sC H F G false A lam (fun N _ _ _ _ => ppsUniformFourBlocks P lam N)) ∧
    (NoisyOWMPC.Negligible fun lam =>
      |((ppsHybridUniformVector P K sC H F G true A lam
          (fun N => iidVec (uniformZq (P.q lam N)) lam)) true).toReal -
        ((ppsMiddleHybrid P K sC H F G true A lam
          (fun N _ _ _ _ => ppsUniformFourBlocks P lam N)) true).toReal|) := by sorry

end PPSLattice

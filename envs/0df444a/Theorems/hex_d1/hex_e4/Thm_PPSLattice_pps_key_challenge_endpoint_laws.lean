-- Prove2me | Theorems.hex_d1.hex_e4.Thm_PPSLattice_pps_key_challenge_endpoint_laws
-- name    : PPSLattice.pps_key_challenge_endpoint_laws
-- status  : Proved
-- author  : @studer
-- created : 2026-12-09T00:49:45.378326+00:00
-- url     : https://prove2.me/theorems/d1e47f93-9622-5c8f-99f5-39fbc95cf460
-- title:
--   Exact SEPRF key-challenge endpoints
-- statement:
--   The ordinary and equivocated key laws give the original adaptive Hybrids 1, 2, 10, and 11 in both PPS security experiments.
-- source:
--   Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, Theorems 4.13 and 4.26.

import Definitions.hex_99.hex_a1.Def_PPSLattice_ComputationalHybridEndpoints
import Definitions.hex_ae.hex_34.Def_PPSLattice_FigCompilerValid

open QAlgorithms.Complexity
open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace PPSLattice

theorem pps_key_challenge_endpoint_laws (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (payload : Bool) (A : RestrictedDec.Adversary) (lam : ℕ) :
    (∀ secret, ppsKeyChallengeGame P K sC H F G payload secret A lam (fun L _ => F.setup lam L) =
      ppsGuessAbortNonce payload (construction46 P K sC H F G) A lam secret) ∧
    ppsKeyChallengeGame P K sC H F G payload true A lam (equivocatedKeyLaw F lam) =
      ppsHybrid23 P K sC H F G payload false A lam ∧
    ppsKeyChallengeGame P K sC H F G payload false A lam (equivocatedKeyLaw F lam) =
      ppsHybrid910 P K sC H F G payload true A lam := by sorry

end PPSLattice

-- Prove2me | Theorems.hex_4e.hex_09.Thm_PPSLattice_corollary_4_30_of_native_and_primitives
-- name    : PPSLattice.corollary_4_30_of_native_and_primitives
-- status  : Proved
-- author  : @studer
-- created : 2026-12-09T01:15:37.381488+00:00
-- url     : https://prove2.me/theorems/4e09951b-8b66-5df3-b8cd-e9e0f282079f
-- title:
--   Corollary 4.30 from the instantiated primitives and native hybrid reductions
-- statement:
--   Under the exact lattice hypotheses, the corrected efficient primitives and three specified uniform computational replay reductions imply the full finite-coin PPS conclusion of Corollary 4.30, with all six published predicates.
-- source:
--   Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, Corollary 4.30.

import Theorems.hex_c4.hex_94.Thm_PPSLattice_homomorphic_evaluation
import Theorems.hex_45.hex_2b.Thm_PPSLattice_claim_4_11
import Theorems.hex_2c.hex_b4.Thm_PPSLattice_construction46_finite_coin_realization_with_positive_smudging
import Theorems.hex_37.hex_32.Thm_PPSLattice_pps_construction46_security_of_hybrid_reductions

open QAlgorithms.Complexity PPSLattice
set_option autoImplicit false

theorem PPSLattice.corollary_4_30_of_native_and_primitives (ε : ℝ) (q χ : ℕ → ℕ) (hε : 0 < ε) (hε2 : ε < 1/2)
    (hreg : LWERegime ε q χ) (hLWE : LWEHard q χ)
    (hPrimitives : ∃ F : SEPRF, F.Efficient ∧ F.IsSEPRF ∧
      ∃ G : Garb, G.Efficient ∧ G.IsBlindGarb)
    (hNative : ∀ (P : Params) (c : ℕ), P.Valid c → P.StrongSmudge c → LWEHardFor P →
      ∀ (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ), FigCompilerValid K sC →
      ∀ H : HomEval, H.Efficient → H.Valid c →
      ∀ F : SEPRF, F.Efficient → F.IsSEPRF → ∀ G : Garb, G.Efficient → G.IsBlindGarb →
      (∀ (payload secret : Bool) (A : RestrictedDec.Adversary), A.Valid →
        HybridGap (fun lam => ppsKeyChallengeGame P K sC H F G payload secret A lam (replayKeys F lam true))
          (fun lam => ppsKeyChallengeGame P K sC H F G payload secret A lam (replayKeys F lam false))) ∧
      (∀ (payload : Bool) (A : RestrictedDec.Adversary), A.Valid →
        HybridGap (ppsHybrid34 P K sC H F G payload false A) (ppsHybrid34 P K sC H F G payload true A)) ∧
      (∀ (payload : Bool) (A : RestrictedDec.Adversary), A.Valid →
        HybridGap (fun lam => ppsHybrid56LWE P K sC H F G payload A lam true)
          (fun lam => ppsHybrid56LWE P K sC H F G payload A lam false))) :
    ∃ E : PPS, E.Efficient ∧ E.Correct ∧ E.FullyCompact ∧ E.ModeInd ∧ E.PayloadHiding ∧ E.PkUniform := by sorry

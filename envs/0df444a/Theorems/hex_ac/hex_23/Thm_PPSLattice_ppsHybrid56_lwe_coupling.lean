-- Prove2me | Theorems.hex_ac.hex_23.Thm_PPSLattice_ppsHybrid56_lwe_coupling
-- name    : PPSLattice.ppsHybrid56_lwe_coupling
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T23:49:45.221605+00:00
-- url     : https://prove2.me/theorems/ac239044-e9d0-555b-a4a1-9643e391891a
-- title:
--   Exact ideal LWE coupling of PPS Hybrids 5 and 6
-- statement:
--   The real LWE experiment with two column blocks has exactly the rewritten Hybrid 5 law. The uniform experiment has exactly the Hybrid 6 law. Both identities hold in the mode and payload experiments, with the same adaptive querying rules.
-- source:
--   Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, Theorems 4.13 and 4.26, transition from Hybrid 5 to Hybrid 6.

import Definitions.hex_d2.hex_9f.Def_PPSLattice_Hybrid56LWEReduction
import Definitions.hex_43.hex_59.Def_PPSLattice_FigureNoiseHybrids

theorem PPSLattice.ppsHybrid56_lwe_coupling (P : PPSLattice.Params)
    (K : QAlgorithms.Complexity.Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : PPSLattice.HomEval) (F : PPSLattice.SEPRF) (G : PPSLattice.Garb)
    (payload : Bool) (A : RestrictedDec.Adversary) (lam : ℕ) (real : Bool)
    (hQ : ∀ N ≥ 1, 0 < P.q lam N) :
    PPSLattice.ppsHybrid56LWE P K sC H F G payload A lam real =
      (if real then PPSLattice.ppsHybrid45 P K sC H F G payload true A lam
       else PPSLattice.ppsHybridUniformVector P K sC H F G payload A lam
          (fun N => PPSLattice.iidVec (PPSLattice.tgLaw (P.q lam N) (P.B lam N)) lam)) := by sorry

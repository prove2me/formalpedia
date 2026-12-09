-- Prove2me | Theorems.hex_83.hex_26.Thm_PPSLattice_pps_hybrid4_hybrid5_negligible
-- name    : PPSLattice.pps_hybrid4_hybrid5_negligible
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T23:52:53.896164+00:00
-- url     : https://prove2.me/theorems/8326cc96-d405-5f27-8ccc-c9ab0b384678
-- title:
--   Negligible adaptive Hybrid 4 to 5 smudging loss
-- statement:
--   For both complete PPS security experiments, the real Figure 1 ciphertext and its rewritten noise form have negligible acceptance-probability gap under the positive-population smudging condition. The condition includes the population-one case and holds for the published paired parameter construction.
-- source:
--   Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, Sections 4.5 and 4.6.

import Definitions.hex_43.hex_59.Def_PPSLattice_FigureNoiseHybrids
import Definitions.hex_df.hex_91.Def_PPSLattice_Params_Valid
import Definitions.hex_79.hex_94.Def_PPSLattice_HomEval_Valid
import Definitions.hex_3f.hex_04.Def_PPSLattice_EventApprox
import Definitions.hex_58.hex_31.Def_PPSLattice_dGauss
import Definitions.hex_5d.hex_3f.Def_NoisyOWMPC_Negligible
import Theorems.hex_00.hex_cf.Thm_PPSLattice_FiniteCoins_discrete_gaussian_discarded_mass_le
import Theorems.hex_1d.hex_08.Thm_PPSLattice_PolyTimeOn_outputLength_le_pow_of_inputLength_le_pow
import Theorems.hex_9b.hex_15.Thm_PPSLattice_memCircuit_eval_encvec
import Theorems.hex_ed.hex_93.Thm_PPSLattice_figD_hybrid_decomposition
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open QAlgorithms.Complexity
open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Polynomial Filter Asymptotics
open scoped Topology

namespace PPSLattice

theorem pps_hybrid4_hybrid5_negligible (P : Params) (c : ℕ) (hP : P.Valid c)
    (hStrong : ∀ k : ℕ, ∃ start : ℕ, ∀ lam ≥ start, ∀ N ≥ 1,
      (lam : ℝ)^k * P.chi lam N * max 1 (Nat.clog 2 N) * Real.sqrt (P.m lam N) *
        (P.m lam N : ℝ)^(c*(dmax N+1)) ≤ P.chit lam N) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (hH : H.Valid c)
    (F : SEPRF) (G : Garb) (payload : Bool) (A : RestrictedDec.Adversary) :
    NoisyOWMPC.Negligible fun lam =>
      |((ppsHybrid45 P K sC H F G payload false A lam) true).toReal -
        ((ppsHybrid45 P K sC H F G payload true A lam) true).toReal| := by sorry

end PPSLattice

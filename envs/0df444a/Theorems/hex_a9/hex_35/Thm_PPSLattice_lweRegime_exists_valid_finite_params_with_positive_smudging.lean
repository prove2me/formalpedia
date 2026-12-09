-- Prove2me | Theorems.hex_a9.hex_35.Thm_PPSLattice_lweRegime_exists_valid_finite_params_with_positive_smudging
-- name    : PPSLattice.lweRegime_exists_valid_finite_params_with_positive_smudging
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T23:44:09.256322+00:00
-- url     : https://prove2.me/theorems/a9353461-1a0d-5f08-914f-cc35f5ab2baf
-- title:
--   Paired LWE parameters with a uniform smudging lower bound
-- statement:
--   For any base LWE regime with positive stretched-exponential modulus-to-noise exponent and ordinary LWE hardness, there are valid parameters for Construction 4.6 that inherit its adaptive LWE hardness and give the finite sampler's exact decryption budget and strict guarded-tag separation.
-- source:
--   Parameter subsection and Construction 4.6 of Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices.

import Mathlib
import Definitions.hex_df.hex_91.Def_PPSLattice_Params_Valid
import Definitions.hex_49.hex_6d.Def_PPSLattice_LWERegime
import Definitions.hex_3b.hex_11.Def_PPSLattice_LWEHard
import Definitions.hex_5a.hex_3c.Def_PPSLattice_LWEHardFor

theorem PPSLattice.lweRegime_exists_valid_finite_params_with_positive_smudging (ε : ℝ) (q χ : ℕ → ℕ) (hε : 0 < ε) (hreg : PPSLattice.LWERegime ε q χ)
    (hLWE : PPSLattice.LWEHard q χ) (c : ℕ) :
    ∃ P : PPSLattice.Params, P.Valid c ∧ PPSLattice.LWEHardFor P ∧
      (∀ k : ℕ, ∃ lam0 : ℕ, ∀ lam ≥ lam0, ∀ N ≥ 1,
        (lam : ℝ)^k * P.chi lam N * (max 1 (Nat.clog 2 N) : ℕ) * Real.sqrt (P.m lam N) *
          (P.m lam N : ℝ)^(c*(PPSLattice.dmax N+1)) ≤ P.chit lam N) ∧
      ∀ lam N, 1 ≤ N →
        (P.m lam N * (P.chit lam N)^2).sqrt +
          Nat.clog 2 N * P.m lam N * P.m lam N * (2*(P.chi lam N)^2+lam) *
            (P.m lam N)^(c*(PPSLattice.dmax N+1)) ≤ P.B lam N ∧
        4*P.B lam N+3 < P.q lam N := by sorry

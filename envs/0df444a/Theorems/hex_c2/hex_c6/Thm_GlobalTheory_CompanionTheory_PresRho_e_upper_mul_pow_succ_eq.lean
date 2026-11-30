-- Prove2me | Theorems.hex_c2.hex_c6.Thm_GlobalTheory_CompanionTheory_PresRho_e_upper_mul_pow_succ_eq
-- name    : GlobalTheory.CompanionTheory.PresRho.e_upper_mul_pow_succ_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:06:40.12043+00:00
-- url     : https://prove2.me/theorems/c2c6dfab-5b8a-579d-9f73-51ed5169d44b
-- title:
--   Pres Rho: e upper mul pow succ eq
-- statement:
--   The Pres Rho construction uses the e upper mul pow succ eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NatOfSimpleLoweringNilpotent.lean#L13-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NatOfSimpleLoweringNilpotent.lean#L13-L40

import Mathlib
import Definitions.hex_59.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActEqZeroOfMem
import Definitions.hex_7c.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NatOfSimpleLoweringNilpotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory.Automorphic.HarishChandra
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PresRho
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.PresRho.e_upper_mul_pow_succ_eq {i j : Fin n} (hij : (j : ℕ) = i + 1) (m : ℕ) :
    e (i, j) * e (j, i) ^ (m + 1) =
      e (j, i) ^ (m + 1) * e (i, j) + ((m : ℂ) + 1) • (e (j, i) ^ m * (e (i, i) - e (j, j))) -
        (((m : ℂ) + 1) * m) • e (j, i) ^ m := by sorry

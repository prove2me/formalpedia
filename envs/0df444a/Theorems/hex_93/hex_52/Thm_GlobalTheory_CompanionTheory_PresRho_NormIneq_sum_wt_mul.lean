-- Prove2me | Theorems.hex_93.hex_52.Thm_GlobalTheory_CompanionTheory_PresRho_NormIneq_sum_wt_mul
-- name    : GlobalTheory.CompanionTheory.PresRho.NormIneq.sum_wt_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:06:52.843064+00:00
-- url     : https://prove2.me/theorems/93529dba-ee22-5964-ab63-2716db0871d6
-- title:
--   Norm Ineq: sum wt mul
-- statement:
--   The Norm Ineq construction uses the sum wt mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOfLowExponentCasimir.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOfLowExponentCasimir.lean#L15-L21

import Mathlib
import Definitions.hex_59.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActEqZeroOfMem
import Definitions.hex_c7.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CasimirElement
import Definitions.hex_5b.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfLowExponentCasimir
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Automorphic.HarishChandra GlobalTheory.CompanionTheory.PresRho
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PresRho GlobalTheory.CompanionTheory.PresRho.NormIneq
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.PresRho.NormIneq.sum_wt_mul (m : Fin n × Fin n →₀ ℕ) (f : Fin n → ℤ) :
    ∑ k, wt m k * f k = m.sum fun a c => (c : ℤ) * (f a.1 - f a.2) := by sorry

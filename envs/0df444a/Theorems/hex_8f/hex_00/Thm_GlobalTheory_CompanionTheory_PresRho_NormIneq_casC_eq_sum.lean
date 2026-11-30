-- Prove2me | Theorems.hex_8f.hex_00.Thm_GlobalTheory_CompanionTheory_PresRho_NormIneq_casC_eq_sum
-- name    : GlobalTheory.CompanionTheory.PresRho.NormIneq.casC_eq_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:08:04.875541+00:00
-- url     : https://prove2.me/theorems/8f005b96-4a52-5b80-a904-0cc3fa750d0d
-- title:
--   Norm Ineq: cas C eq sum
-- statement:
--   The Norm Ineq construction uses the cas C eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOfLowExponentCasimir.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOfLowExponentCasimir.lean#L11-L13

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

theorem GlobalTheory.CompanionTheory.PresRho.NormIneq.casC_eq_sum (σ : Fin n → ℂ) :
    casC σ = ∑ a, σ a ^ 2 + ∑ a, σ a * ((n : ℂ) - 1 - 2 * ((a : ℕ) : ℂ)) := by sorry

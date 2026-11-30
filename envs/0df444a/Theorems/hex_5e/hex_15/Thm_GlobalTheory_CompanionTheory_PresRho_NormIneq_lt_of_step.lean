-- Prove2me | Theorems.hex_5e.hex_15.Thm_GlobalTheory_CompanionTheory_PresRho_NormIneq_lt_of_step
-- name    : GlobalTheory.CompanionTheory.PresRho.NormIneq.lt_of_step
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:08:05.21421+00:00
-- url     : https://prove2.me/theorems/5e15a878-dd34-5007-b79b-9d47aa2d98de
-- title:
--   Norm Ineq: lt of step
-- statement:
--   The Norm Ineq construction uses the lt of step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOfLowExponentCasimir.lean#L23-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOfLowExponentCasimir.lean#L23-L33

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

theorem GlobalTheory.CompanionTheory.PresRho.NormIneq.lt_of_step {f : Fin n → ℤ} (h : ∀ i j : Fin n, (j : ℕ) = i + 1 → f j < f i) :
    ∀ (d : ℕ) (i j : Fin n), (j : ℕ) = i + d + 1 → f j < f i := by sorry

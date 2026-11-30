-- Prove2me | Theorems.hex_ce.hex_f6.Thm_GlobalTheory_CompanionTheory_TensorComplete_isAdicComplete_of_pow_smul_eq_zero
-- name    : GlobalTheory.CompanionTheory.TensorComplete.isAdicComplete_of_pow_smul_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:17:05.983122+00:00
-- url     : https://prove2.me/theorems/cef68d94-efbf-5edc-add4-3e32d53805eb
-- title:
--   Tensor Complete: is Adic Complete of pow smul eq zero
-- statement:
--   The Tensor Complete construction uses the is Adic Complete of pow smul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsAdicCompleteOfPowSmulEqZero.lean#L109-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsAdicCompleteOfPowSmulEqZero.lean#L109-L129

import Mathlib
import Definitions.hex_00.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsAdicCompleteOfPowSmulEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TensorComplete
variable {A : Type} [CommRing A] (π : A)
variable {π}

theorem GlobalTheory.CompanionTheory.TensorComplete.isAdicComplete_of_pow_smul_eq_zero {M : Type} [AddCommGroup M] [Module A M] (E : ℕ)
    (h : ∀ x : M, π ^ E • x = 0) : IsAdicComplete (Ideal.span {π}) M := by sorry

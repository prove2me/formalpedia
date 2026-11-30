-- Prove2me | Theorems.hex_51.hex_a8.Thm_GlobalTheory_CompanionTheory_TensorComplete_isAdicComplete_fin_pi
-- name    : GlobalTheory.CompanionTheory.TensorComplete.isAdicComplete_fin_pi
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:16:53.054805+00:00
-- url     : https://prove2.me/theorems/51a84943-96c9-5d41-b9de-f8dd7de12cf2
-- title:
--   Tensor Complete: is Adic Complete fin pi
-- statement:
--   The Tensor Complete construction uses the is Adic Complete fin pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsAdicCompleteOfPowSmulEqZero.lean#L92-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsAdicCompleteOfPowSmulEqZero.lean#L92-L107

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

theorem GlobalTheory.CompanionTheory.TensorComplete.isAdicComplete_fin_pi {M : Type} [AddCommGroup M] [Module A M]
    (h : IsAdicComplete (Ideal.span {π}) M) (n : ℕ) :
    IsAdicComplete (Ideal.span {π}) (Fin n → M) := by sorry

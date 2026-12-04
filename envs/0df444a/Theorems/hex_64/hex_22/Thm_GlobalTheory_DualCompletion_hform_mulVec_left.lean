-- Prove2me | Theorems.hex_64.hex_22.Thm_GlobalTheory_DualCompletion_hform_mulVec_left
-- name    : GlobalTheory.DualCompletion.hform_mulVec_left
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:52:22.883806+00:00
-- url     : https://prove2.me/theorems/642201ad-655a-50ee-807b-f0758d8a4bae
-- title:
--   Dual Completion: hform mul Vec left
-- statement:
--   The Dual Completion construction uses the hform mul Vec left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryCompletionMapsDualLattices.lean#L13-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryCompletionMapsDualLattices.lean#L13-L21

import Mathlib
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.UG

theorem GlobalTheory.DualCompletion.hform_mulVec_left {A : Type} [CommRing A] {n : ℕ} (τ : A →+* A) (J B : Matrix (Fin n) (Fin n) A)
    (t x : Fin n → A) : hform τ J (B *ᵥ t) x = ∑ a, τ (t a) * ((cT τ B * J) *ᵥ x) a := by sorry

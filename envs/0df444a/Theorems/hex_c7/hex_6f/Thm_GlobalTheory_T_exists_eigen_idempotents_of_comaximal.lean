-- Prove2me | Theorems.hex_c7.hex_6f.Thm_GlobalTheory_T_exists_eigen_idempotents_of_comaximal
-- name    : GlobalTheory.T.exists_eigen_idempotents_of_comaximal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:19:07.94375+00:00
-- url     : https://prove2.me/theorems/c76f52e6-419c-466f-92cc-63a63fb2f6a3
-- title:
--   T: exists eigen idempotents of comaximal
-- statement:
--   The T construction uses the exists eigen idempotents of comaximal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenIdempotentsOfComaximalStatement.lean#L6-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenIdempotentsOfComaximalStatement.lean#L6-L13

import Mathlib
import Definitions.hex_7e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIdempotentsOfComaximal
import Mathlib
import Definitions.hex_f2.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIdempotentsOfComaximalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_eigen_idempotents_of_comaximal : ∀ {C : Type} [CommRing C] {A : Type} [CommRing A] {W : Type u} [AddCommGroup W] [Module C W]
  (σ : A →+* Module.End C W) (a : ℕ) (χ : Fin a → A →+* C),
  (∀ i j, i ≠ j → Ideal.span (Set.range fun x => χ i x - χ j x) = ⊤) →
  ∃ e : Fin a → Module.End C W,
    (∀ i (T : Module.End C W), (∀ c, T * σ c = σ c * T) → T * e i = e i * T) ∧
    (∀ i w, (∀ c, σ c w = χ i c • w) → e i w = w) ∧
    (∀ i j w, j ≠ i → (∀ c, σ c w = χ j c • w) → e i w = 0) := by sorry

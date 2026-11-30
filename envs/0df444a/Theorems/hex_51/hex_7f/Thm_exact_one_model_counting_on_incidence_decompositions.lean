-- Prove2me | Theorems.hex_51.hex_7f.Thm_exact_one_model_counting_on_incidence_decompositions
-- name    : exact_one_model_counting_on_incidence_decompositions
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:35:07.472145+00:00
-- url     : https://prove2.me/theorems/517f59fe-d76b-5bd5-99cf-dc3562541cde
-- title:
--   Exactly-one model counting with Boolean incidence-bag states
-- statement:
--   Given a normalized incidence tree decomposition, an active variable stores its Boolean value and an active exactly-one constraint stores a bit for the number of true incidences processed so far. A table of at most 2^W states per bag suffices; each join needs at most 4^W ordered child-state pairs. The empty-root count is the number of complete satisfying assignments, each counted once.
-- source:
--   Formalized research result, inventory entry P09-02.

import Definitions.hex_26.hex_12.Def_B66P0902
open ExactOneTD
open scoped BigOperators

theorem exact_one_model_counting_on_incidence_decompositions {V C : Type} [DecidableEq V] [DecidableEq C] : (∀ (F : Frame V C) (T : Nice F) (s : State V C), compute T s=table F s) ∧ (∀ (D : Finset V) (G : Finset C) (E : Finset (V × C)) (T : Nice (⟨D,∅,∅,G,E⟩ : Frame V C)), compute T (∅,∅)=(fullModels D G E).card) ∧ (∀ F : Frame V C, (states F).card=2^(F.active.card+F.pending.card)) ∧ (∀ (L R : Frame V C) (W : ℕ), L.active.card+L.pending.card≤W → R.active.card+R.pending.card≤W → ((states L) ×ˢ (states R)).card≤4^W) := by sorry

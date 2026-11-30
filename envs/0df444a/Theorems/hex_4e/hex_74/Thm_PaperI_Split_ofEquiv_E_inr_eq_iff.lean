-- Prove2me | Theorems.hex_4e.hex_74.Thm_PaperI_Split_ofEquiv_E_inr_eq_iff
-- name    : PaperI.Split.ofEquiv.E_inr_eq_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:45:23.566424+00:00
-- url     : https://prove2.me/theorems/4e743e0a-bcca-4be5-8fa2-679088540efb
-- title:
--   of Equiv: E inr eq iff
-- statement:
--   The of Equiv construction uses the E inr eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridge.lean#L229-L230
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridge.lean#L229-L230

module
public import Mathlib
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open Classical Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {p m : ℕ} (E : Fin p ⊕ Fin m ≃ V)
variable {G E}
variable (hcl : ∀ i j : Fin p, i ≠ j → G.Adj (E (Sum.inl i)) (E (Sum.inl j)))
variable (hind : ∀ a b : Fin m, ¬ G.Adj (E (Sum.inr a)) (E (Sum.inr b)))
open PaperI.Split PaperI.Split.ofEquiv
omit [Fintype V] [DecidableEq V]

theorem PaperI.Split.ofEquiv.E_inr_eq_iff (v w : Fin m) : E (Sum.inr v) = E (Sum.inr w) ↔ v = w := by sorry

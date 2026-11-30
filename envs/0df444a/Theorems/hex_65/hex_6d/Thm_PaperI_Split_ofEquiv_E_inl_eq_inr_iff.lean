-- Prove2me | Theorems.hex_65.hex_6d.Thm_PaperI_Split_ofEquiv_E_inl_eq_inr_iff
-- name    : PaperI.Split.ofEquiv.E_inl_eq_inr_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:45:39.799705+00:00
-- url     : https://prove2.me/theorems/656d8e47-4592-4660-92c8-2ab275bf5646
-- title:
--   of Equiv: E inl eq inr iff
-- statement:
--   The of Equiv construction uses the E inl eq inr iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridge.lean#L233-L234
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridge.lean#L233-L234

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

theorem PaperI.Split.ofEquiv.E_inl_eq_inr_iff (i : Fin p) (v : Fin m) : E (Sum.inl i) = E (Sum.inr v) ↔ False := by sorry

-- Prove2me | Theorems.hex_ce.hex_d0.Thm_PaperI_Split_ofEquiv_edgeMap_surj
-- name    : PaperI.Split.ofEquiv.edgeMap_surj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:46:00.422999+00:00
-- url     : https://prove2.me/theorems/ced0092d-d951-4317-9d8b-f1a2b09893ae
-- title:
--   of Equiv: edge Map surj
-- statement:
--   The of Equiv construction uses the edge Map surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridge.lean#L260-L273
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridge.lean#L260-L273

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
omit [DecidableEq V]
include hind

theorem PaperI.Split.ofEquiv.edgeMap_surj {e : Sym2 V} (he : e ∈ G.edgeFinset) : ∃ e₀, edgeMap G E e₀ = e := by sorry

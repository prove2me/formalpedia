-- Prove2me | Theorems.hex_89.hex_ac.Thm_PaperI_Split_ofEquiv_edgeMap_mem_edgesIn_iff
-- name    : PaperI.Split.ofEquiv.edgeMap_mem_edgesIn_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:49:58.419545+00:00
-- url     : https://prove2.me/theorems/89acc6ec-d506-4b17-854d-fca62ab4a835
-- title:
--   of Equiv: edge Map mem edges In iff
-- statement:
--   The of Equiv construction uses the edge Map mem edges In iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridge.lean#L367-L376
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridge.lean#L367-L376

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
include hcl

theorem PaperI.Split.ofEquiv.edgeMap_mem_edgesIn_iff (e : (Split.ofEquiv G E).Edge)
    (T : (Split.ofEquiv G E).Triangle) :
    edgeMap G E e ∈ edgesIn G (triMap G E T) ↔ (Split.ofEquiv G E).edgeMem e T := by sorry

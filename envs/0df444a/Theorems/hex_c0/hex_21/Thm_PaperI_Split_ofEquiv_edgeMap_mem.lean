-- Prove2me | Theorems.hex_c0.hex_21.Thm_PaperI_Split_ofEquiv_edgeMap_mem
-- name    : PaperI.Split.ofEquiv.edgeMap_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:44:59.770744+00:00
-- url     : https://prove2.me/theorems/c0215bec-f0a0-5755-bd16-67d65e831a4d
-- title:
--   of Equiv: edge Map mem
-- statement:
--   The of Equiv construction uses the edge Map mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridge.lean#L242-L245
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridge.lean#L242-L245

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
include hcl

theorem PaperI.Split.ofEquiv.edgeMap_mem (e : (Split.ofEquiv G E).Edge) : edgeMap G E e ∈ G.edgeFinset := by sorry

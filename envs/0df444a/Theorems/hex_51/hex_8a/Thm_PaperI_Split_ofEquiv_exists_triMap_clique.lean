-- Prove2me | Theorems.hex_51.hex_8a.Thm_PaperI_Split_ofEquiv_exists_triMap_clique
-- name    : PaperI.Split.ofEquiv.exists_triMap_clique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:49:24.685789+00:00
-- url     : https://prove2.me/theorems/518a6830-921d-5b6f-a768-15c34487f567
-- title:
--   of Equiv: exists tri Map clique
-- statement:
--   The of Equiv construction uses the exists tri Map clique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridge.lean#L315-L331
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridge.lean#L315-L331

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
omit [Fintype V]

theorem PaperI.Split.ofEquiv.exists_triMap_clique {i j k : Fin p} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ T, triMap G E T = {E (Sum.inl i), E (Sum.inl j), E (Sum.inl k)} := by sorry

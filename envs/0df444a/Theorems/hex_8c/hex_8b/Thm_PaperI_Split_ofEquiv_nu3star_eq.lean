-- Prove2me | Theorems.hex_8c.hex_8b.Thm_PaperI_Split_ofEquiv_nu3star_eq
-- name    : PaperI.Split.ofEquiv.nu3star_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:44:57.752212+00:00
-- url     : https://prove2.me/theorems/8c8bea28-e118-4c9c-9f6b-d1f9ef494538
-- title:
--   of Equiv: nu3star eq
-- statement:
--   The of Equiv construction uses the nu3star eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridge.lean#L409-L461
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridge.lean#L409-L461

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
include hcl hind

theorem PaperI.Split.ofEquiv.nu3star_eq : (Split.ofEquiv G E).nu3star = fracPackingNumber G := by sorry

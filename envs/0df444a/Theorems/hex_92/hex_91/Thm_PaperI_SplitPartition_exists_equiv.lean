-- Prove2me | Theorems.hex_92.hex_91.Thm_PaperI_SplitPartition_exists_equiv
-- name    : PaperI.SplitPartition.exists_equiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:50:08.988585+00:00
-- url     : https://prove2.me/theorems/9291580a-cd93-4fca-9866-04499ee98da4
-- title:
--   Split Partition: exists equiv
-- statement:
--   A split partition yields an identification `Fin p ⊕ Fin m ≃ V` that sends `Fin p` onto the
--   clique part and `Fin m` onto the independent part.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridge.lean#L473-L483
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridge.lean#L473-L483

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

theorem PaperI.SplitPartition.exists_equiv {V : Type*} [Finite V] {G : SimpleGraph V}
    (P : SplitPartition G) :
    ∃ (p m : ℕ) (E : Fin p ⊕ Fin m ≃ V), (∀ i, E (Sum.inl i) ∈ P.clique) ∧
      ∀ a, E (Sum.inr a) ∈ P.independent := by sorry

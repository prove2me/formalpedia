-- Prove2me | Theorems.hex_71.hex_9c.Thm_MarshallHall_GeneralGrushko_exists_separated_generators_of_edge_bound
-- name    : MarshallHall.GeneralGrushko.exists_separated_generators_of_edge_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:19:03.330996+00:00
-- url     : https://prove2.me/theorems/719ce2c6-8e3f-55c6-9c64-9590a8575889
-- title:
--   General Grushko: exists separated generators of edge bound
-- statement:
--   The General Grushko construction uses the exists separated generators of edge bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoEdge.lean#L249-L276
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoEdge.lean#L249-L276

import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type u} [Group G] [Group H]
  {V : Type v} [Fintype V] [Quiver V] [HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]

theorem MarshallHall.GeneralGrushko.exists_separated_generators_of_edge_bound {n : ℕ}
    (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
    (hfree : ReverseFree (V := V)) (hgen : M.IsGenerating)
    (hcard : Fintype.card (AllArrow (V := V)) ≤ 2 * n) :
    ∃ s : Fin n → Sum G H,
      Subgroup.closure (Set.range (separatedMap ∘ s)) = ⊤ := by sorry

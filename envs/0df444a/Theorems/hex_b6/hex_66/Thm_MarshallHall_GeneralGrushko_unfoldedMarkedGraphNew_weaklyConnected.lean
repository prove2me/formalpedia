-- Prove2me | Theorems.hex_b6.hex_66.Thm_MarshallHall_GeneralGrushko_unfoldedMarkedGraphNew_weaklyConnected
-- name    : MarshallHall.GeneralGrushko.unfoldedMarkedGraphNew_weaklyConnected
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:25:20.814747+00:00
-- url     : https://prove2.me/theorems/b6666e9b-d505-5eeb-9c77-dc29a6e478a8
-- title:
--   General Grushko: unfolded Marked Graph New weakly Connected
-- statement:
--   The General Grushko construction uses the unfolded Marked Graph New weakly Connected property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L1780-L1798
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L1780-L1798

import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_40.hex_54.Def_MarshallHall_GrushkoUnfold
set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type v} [Group G] [Group H]
  {V : Type u} [Fintype V] [Quiver V] [HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]

theorem MarshallHall.GeneralGrushko.unfoldedMarkedGraphNew_weaklyConnected {n : ℕ}
    (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
    (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = M.base)
    (hconn : M.WeaklyConnected) :
    (@MarkedBinaryGraph.WeaklyConnected n G H
      (UnfoldVertex (allArrowSource e₀)) _ _
      (unfoldQuiver M.labeling e₀) (unfoldHasReverse M.labeling e₀)
      (unfoldedMarkedGraphNew M e₀ ha)) := by sorry

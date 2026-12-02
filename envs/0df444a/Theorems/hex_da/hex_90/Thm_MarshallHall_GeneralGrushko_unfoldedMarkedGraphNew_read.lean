-- Prove2me | Theorems.hex_da.hex_90.Thm_MarshallHall_GeneralGrushko_unfoldedMarkedGraphNew_read
-- name    : MarshallHall.GeneralGrushko.unfoldedMarkedGraphNew_read
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:25:18.942143+00:00
-- url     : https://prove2.me/theorems/da909815-d4e0-5495-a0d2-dd780ed13002
-- title:
--   General Grushko: unfolded Marked Graph New read
-- statement:
--   The General Grushko construction uses the unfolded Marked Graph New read property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L1722-L1757
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L1722-L1757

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

theorem MarshallHall.GeneralGrushko.unfoldedMarkedGraphNew_read {n : ℕ}
    (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
    (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = M.base) (i : Fin n) :
    (@MarkedBinaryGraph.read n G H (UnfoldVertex (allArrowSource e₀)) _ _
      (unfoldQuiver M.labeling e₀) (unfoldHasReverse M.labeling e₀)
      (unfoldedMarkedGraphNew M e₀ ha)) i = M.read i := by sorry

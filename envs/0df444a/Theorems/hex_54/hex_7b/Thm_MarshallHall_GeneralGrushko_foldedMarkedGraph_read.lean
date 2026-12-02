-- Prove2me | Theorems.hex_54.hex_7b.Thm_MarshallHall_GeneralGrushko_foldedMarkedGraph_read
-- name    : MarshallHall.GeneralGrushko.foldedMarkedGraph_read
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:18:38.801525+00:00
-- url     : https://prove2.me/theorems/547b3341-d36a-557e-b849-a1dc7c307422
-- title:
--   General Grushko: folded Marked Graph read
-- statement:
--   The General Grushko construction uses the folded Marked Graph read property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L1503-L1520
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L1503-L1520

import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {V : Type u} [Fintype V]
variable {G H : Type v} [Group G] [Group H]
  [qV : Quiver V] [hV : HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]

theorem MarshallHall.GeneralGrushko.foldedMarkedGraph_read {n : ℕ}
    (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
    {a b : V} (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = a)
    (q : @Quiver.Path V _ (allArrowTarget e₀) b)
    (hq : foldPathAvoid e₀ q)
    (hread : M.labeling.pathRead q =
      (separatedMap (allArrowLabel M.labeling e₀))⁻¹) :
    (@MarkedBinaryGraph.read n G H (foldVertex a b) _ _
      (foldQuiver e₀) (foldHasReverse e₀)
      (foldedMarkedGraph M e₀ ha q hq)) = M.read := by sorry

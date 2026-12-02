-- Prove2me | Theorems.hex_4c.hex_84.Thm_MarshallHall_GeneralGrushko_foldedMarkedGraphSymm_isGenerating
-- name    : MarshallHall.GeneralGrushko.foldedMarkedGraphSymm_isGenerating
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:18:40.006627+00:00
-- url     : https://prove2.me/theorems/4c849f9a-4b25-5979-9392-4052747ed9b6
-- title:
--   General Grushko: folded Marked Graph Symm is Generating
-- statement:
--   The General Grushko construction uses the folded Marked Graph Symm is Generating property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L1589-L1607
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L1589-L1607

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

theorem MarshallHall.GeneralGrushko.foldedMarkedGraphSymm_isGenerating {n : ℕ}
    (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
    {a b : V} (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = a)
    (q : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV)
      ((@Quiver.Symmetrify.of V qV).obj (allArrowTarget e₀))
      ((@Quiver.Symmetrify.of V qV).obj b))
    (hq : foldSymmPathAvoid e₀ q)
    (hread : M.labeling.symmPathRead q =
      (separatedMap (allArrowLabel M.labeling e₀))⁻¹)
    (hM : M.IsGenerating) :
    (@MarkedBinaryGraph.IsGenerating n G H (foldVertex a b) _ _
      (foldQuiver e₀) (foldHasReverse e₀)
      (foldedMarkedGraphSymm M e₀ ha q hq)) := by sorry

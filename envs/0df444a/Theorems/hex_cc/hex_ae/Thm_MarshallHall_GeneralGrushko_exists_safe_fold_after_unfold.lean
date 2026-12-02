-- Prove2me | Theorems.hex_cc.hex_ae.Thm_MarshallHall_GeneralGrushko_exists_safe_fold_after_unfold
-- name    : MarshallHall.GeneralGrushko.exists_safe_fold_after_unfold
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:26:34.263262+00:00
-- url     : https://prove2.me/theorems/ccaea65a-42a8-5762-94bd-c7a8db564534
-- title:
--   General Grushko: exists safe fold after unfold
-- statement:
--   The General Grushko construction uses the exists safe fold after unfold property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L1831-L1955
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L1831-L1955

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

theorem MarshallHall.GeneralGrushko.exists_safe_fold_after_unfold {n : ℕ}
    (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
    (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = M.base)
    {b : Symmetrify V}
    (q : @Quiver.Path (Symmetrify V)
      (@Quiver.symmetrifyQuiver V _) (show V from allArrowTarget e₀)
      b)
    (hb : (show V from b) ≠ allArrowSource e₀)
    (hq : M.labeling.symmIsMonochromatic q
      (unfoldEdgeColor M.labeling e₀))
    (hread : M.labeling.symmPathRead q =
      (separatedMap (allArrowLabel M.labeling e₀))⁻¹)
    (hgen : M.IsGenerating) (hconn : M.WeaklyConnected) :
    letI : Fintype (UnfoldVertex (allArrowSource e₀)) :=
      unfoldVertexFintype (allArrowSource e₀)
    letI : Quiver (UnfoldVertex (allArrowSource e₀)) :=
      unfoldQuiver M.labeling e₀
    letI : HasInvolutiveReverse (UnfoldVertex (allArrowSource e₀)) :=
      unfoldHasReverse M.labeling e₀
    letI (x y : UnfoldVertex (allArrowSource e₀)) : Fintype (x ⟶ y) :=
      unfoldQuiverHomFintype M.labeling e₀ x y
    ∃ e₁ : AllArrow,
      ∃ ha₁ : allArrowSource e₁ = unfoldNew (allArrowSource e₀),
        ∃ q₁ : @Quiver.Path
          (Symmetrify (UnfoldVertex (allArrowSource e₀)))
          (@Quiver.symmetrifyQuiver (UnfoldVertex (allArrowSource e₀))
            (unfoldQuiver M.labeling e₀))
          ((@Quiver.Symmetrify.of (UnfoldVertex (allArrowSource e₀))
            (unfoldQuiver M.labeling e₀)).obj (allArrowTarget e₁))
          ((@Quiver.Symmetrify.of (UnfoldVertex (allArrowSource e₀))
            (unfoldQuiver M.labeling e₀)).obj
            (unfoldVertexAt M.labeling (allArrowSource e₀) e₀
              (show V from b) (unfoldEdgeColor M.labeling e₀))),
          ∃ hq₁ : foldSymmPathAvoid (qV := unfoldQuiver M.labeling e₀)
              e₁ q₁,
            @MarkedBinaryGraph.IsGenerating n G H
                (foldVertex (unfoldNew (allArrowSource e₀))
                  (unfoldVertexAt M.labeling (allArrowSource e₀) e₀
                    (show V from b) (unfoldEdgeColor M.labeling e₀)))
                _ _ (foldQuiver e₁) (foldHasReverse e₁)
                (foldedMarkedGraphSymm
                  (unfoldedMarkedGraphNew M e₀ ha) e₁ ha₁ q₁ hq₁) ∧
            @MarkedBinaryGraph.WeaklyConnected n G H
                (foldVertex (unfoldNew (allArrowSource e₀))
                  (unfoldVertexAt M.labeling (allArrowSource e₀) e₀
                    (show V from b) (unfoldEdgeColor M.labeling e₀)))
                _ _ (foldQuiver e₁) (foldHasReverse e₁)
                (foldedMarkedGraphSymm
                  (unfoldedMarkedGraphNew M e₀ ha) e₁ ha₁ q₁ hq₁) ∧
            Fintype.card (foldVertex (unfoldNew (allArrowSource e₀))
              (unfoldVertexAt M.labeling (allArrowSource e₀) e₀
                (show V from b) (unfoldEdgeColor M.labeling e₀))) <
              Fintype.card (UnfoldVertex (allArrowSource e₀)) := by sorry

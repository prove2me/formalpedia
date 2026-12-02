-- Prove2me | Theorems.hex_79.hex_65.Thm_MarshallHall_GeneralGrushko_foldedMarkedGraph_weaklyConnected
-- name    : MarshallHall.GeneralGrushko.foldedMarkedGraph_weaklyConnected
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:20:31.564603+00:00
-- url     : https://prove2.me/theorems/7965fbd9-dc78-53e0-ad48-4372a92c6a25
-- title:
--   General Grushko: folded Marked Graph weakly Connected
-- statement:
--   The General Grushko construction uses the folded Marked Graph weakly Connected property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L1631-L1645
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L1631-L1645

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

theorem MarshallHall.GeneralGrushko.foldedMarkedGraph_weaklyConnected {n : ℕ}
    (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
    {a b : V} (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = a)
    (q : @Quiver.Path V _ (allArrowTarget e₀) b)
    (hq : foldPathAvoid e₀ q)
    (hM : M.WeaklyConnected) :
    @MarkedBinaryGraph.WeaklyConnected n G H (foldVertex a b) _ _
      (foldQuiver e₀) (foldHasReverse e₀)
      (foldedMarkedGraph M e₀ ha q hq) := by sorry

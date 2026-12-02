-- Prove2me | Theorems.hex_c0.hex_da.Thm_MarshallHall_GeneralGrushko_exists_safe_or_reused_fold_data
-- name    : MarshallHall.GeneralGrushko.exists_safe_or_reused_fold_data
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:20:41.437839+00:00
-- url     : https://prove2.me/theorems/c0da26a0-ff93-5d7c-b87a-51bd9aa7848b
-- title:
--   General Grushko: exists safe or reused fold data
-- statement:
--   The General Grushko construction uses the exists safe or reused fold data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L1698-L1713
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L1698-L1713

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

theorem MarshallHall.GeneralGrushko.exists_safe_or_reused_fold_data
    {a b : Symmetrify V}
    (p : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) a b)
    (hp : p.length ≠ 0) :
    ∃ c : Symmetrify V,
      ∃ e : @Quiver.Hom (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) a c,
        ∃ q : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) c b,
          p = e.toPath.comp q ∧
          (foldSymmPathAvoid (symmOrientedArrow e) q ∨
              SymmEdgeOccurrence (qV := qV) (symmOrientedArrow e) q) := by sorry

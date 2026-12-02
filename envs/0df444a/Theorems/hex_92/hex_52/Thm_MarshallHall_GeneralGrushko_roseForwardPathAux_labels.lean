-- Prove2me | Theorems.hex_92.hex_52.Thm_MarshallHall_GeneralGrushko_roseForwardPathAux_labels
-- name    : MarshallHall.GeneralGrushko.roseForwardPathAux_labels
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:19:15.025491+00:00
-- url     : https://prove2.me/theorems/9252c34e-6785-5b63-811d-d405f158d27b
-- title:
--   General Grushko: rose Forward Path Aux labels
-- statement:
--   The General Grushko construction uses the rose Forward Path Aux labels property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoRose.lean#L183-L199
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoRose.lean#L183-L199

import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
import Definitions.hex_da.hex_80.Def_MarshallHall_GrushkoRose
set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]

theorem MarshallHall.GeneralGrushko.roseForwardPathAux_labels {n : ℕ} (w : Fin n → List (Sum G H))
    (i : Fin n) :
    ∀ (k : ℕ) (hk : k ≤ (w i).length),
      (roseLabelling w).pathLabels
          (roseForwardPathAux w i k hk) = (w i).take k := by sorry

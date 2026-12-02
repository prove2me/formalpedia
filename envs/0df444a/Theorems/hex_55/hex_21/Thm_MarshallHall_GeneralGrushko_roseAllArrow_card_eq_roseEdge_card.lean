-- Prove2me | Theorems.hex_55.hex_21.Thm_MarshallHall_GeneralGrushko_roseAllArrow_card_eq_roseEdge_card
-- name    : MarshallHall.GeneralGrushko.roseAllArrow_card_eq_roseEdge_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:20:20.589512+00:00
-- url     : https://prove2.me/theorems/55216885-6ac1-5d57-b2bf-1969ceb82107
-- title:
--   General Grushko: rose All Arrow card eq rose Edge card
-- statement:
--   The General Grushko construction uses the rose All Arrow card eq rose Edge card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoInvariant.lean#L105-L108
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoInvariant.lean#L105-L108

import Definitions.hex_da.hex_80.Def_MarshallHall_GrushkoRose
import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_6c.hex_b0.Def_MarshallHall_GrushkoInvariant
set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]

theorem MarshallHall.GeneralGrushko.roseAllArrow_card_eq_roseEdge_card {n : ℕ}
    (w : Fin n → List (Sum G H)) :
    Fintype.card (AllArrow (V := RoseVertex w)) = Fintype.card (RoseEdge w) := by sorry

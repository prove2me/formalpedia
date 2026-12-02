-- Prove2me | Theorems.hex_67.hex_74.Thm_MarshallHall_GeneralGrushko_roseAllArrow_card_le_euler
-- name    : MarshallHall.GeneralGrushko.roseAllArrow_card_le_euler
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:21:49.560239+00:00
-- url     : https://prove2.me/theorems/67745e9a-13d4-5b9c-a89c-98ac9bc783bc
-- title:
--   General Grushko: rose All Arrow card le euler
-- statement:
--   The General Grushko construction uses the rose All Arrow card le euler property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoInvariant.lean#L110-L116
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoInvariant.lean#L110-L116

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

theorem MarshallHall.GeneralGrushko.roseAllArrow_card_le_euler {n : ℕ}
    (w : Fin n → List (Sum G H)) :
    Fintype.card (AllArrow (V := RoseVertex w)) ≤
      2 * (n + Fintype.card (RoseVertex w) - 1) := by sorry

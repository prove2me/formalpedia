-- Prove2me | Theorems.hex_cd.hex_87.Thm_MarshallHall_GeneralGrushko_path_length_cast
-- name    : MarshallHall.GeneralGrushko.path_length_cast
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:14:28.016402+00:00
-- url     : https://prove2.me/theorems/cd870c1f-45fa-55ab-a648-6c1ad82143f0
-- title:
--   General Grushko: path length cast
-- statement:
--   The General Grushko construction uses the path length cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L28-L31
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L28-L31

import Definitions.hex_47.hex_fa.Def_MarshallHall_GrushkoFold
import Mathlib.Combinatorics.Quiver.Cast
import Mathlib.Combinatorics.Quiver.Symmetric
import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type u} {V : Type v} [Group G] [Group H] [Quiver V]
  [HasInvolutiveReverse V]

theorem MarshallHall.GeneralGrushko.path_length_cast {a b a' b' : V} (ha : a = a') (hb : b = b')
    (p : Path a b) : (p.cast ha hb).length = p.length := by sorry

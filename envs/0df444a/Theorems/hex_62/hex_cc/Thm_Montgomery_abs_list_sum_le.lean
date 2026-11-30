-- Prove2me | Theorems.hex_62.hex_cc.Thm_Montgomery_abs_list_sum_le
-- name    : Montgomery.abs_list_sum_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:49:48.552891+00:00
-- url     : https://prove2.me/theorems/62cc36f7-d817-4e39-8822-cd3375b431d4
-- title:
--   Montgomery: abs list sum le
-- statement:
--   The Montgomery construction uses the abs list sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Move.lean#L68-L74
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Move.lean#L68-L74

module
public import Definitions.hex_e6.hex_bb.Def_Montgomery_Gadgets
public import Definitions.hex_06.hex_55.Def_Montgomery_Split
public import Definitions.hex_7d.hex_2a.Def_Montgomery_Move
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}

theorem Montgomery.abs_list_sum_le {α : Type*} (L : List α) (f : α → ℝ) :
    |(L.map f).sum| ≤ (L.map fun x => |f x|).sum := by sorry

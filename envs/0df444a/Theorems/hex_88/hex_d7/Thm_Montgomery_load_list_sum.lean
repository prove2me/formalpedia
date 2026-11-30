-- Prove2me | Theorems.hex_88.hex_d7.Thm_Montgomery_load_list_sum
-- name    : Montgomery.load_list_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:48:23.486816+00:00
-- url     : https://prove2.me/theorems/88d713d6-47bb-56ff-920e-74b8248aa80d
-- title:
--   Montgomery: load list sum
-- statement:
--   The Montgomery construction uses the load list sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Move.lean#L50-L54
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Move.lean#L50-L54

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

theorem Montgomery.load_list_sum {α : Type*} (L : List α) (f : α → Finset V → ℝ) (p q : V) :
    load r G (L.map f).sum p q = (L.map fun x => load r G (f x) p q).sum := by sorry

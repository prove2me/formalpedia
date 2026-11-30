-- Prove2me | Theorems.hex_57.hex_59.Thm_Montgomery_total_list_sum
-- name    : Montgomery.total_list_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:49:37.79037+00:00
-- url     : https://prove2.me/theorems/5759d9b4-c02f-4e20-bf60-0584194d2272
-- title:
--   Montgomery: total list sum
-- statement:
--   The Montgomery construction uses the total list sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Move.lean#L56-L60
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Move.lean#L56-L60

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

theorem Montgomery.total_list_sum {α : Type*} (L : List α) (f : α → Finset V → ℝ) :
    total r G (L.map f).sum = (L.map fun x => total r G (f x)).sum := by sorry

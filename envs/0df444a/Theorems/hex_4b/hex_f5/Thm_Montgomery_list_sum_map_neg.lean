-- Prove2me | Theorems.hex_4b.hex_f5.Thm_Montgomery_list_sum_map_neg
-- name    : Montgomery.list_sum_map_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:20:24.88073+00:00
-- url     : https://prove2.me/theorems/4bf5fc42-2599-5150-bb1e-4f9c8d682910
-- title:
--   Montgomery: list sum map neg
-- statement:
--   The Montgomery construction uses the list sum map neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Split.lean#L71-L77
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Split.lean#L71-L77

module
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
public import Definitions.hex_06.hex_55.Def_Montgomery_Split
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}

theorem Montgomery.list_sum_map_neg {α : Type*} (L : List α) (f : α → ℝ) :
    (L.map fun x => -f x).sum = -(L.map f).sum := by sorry

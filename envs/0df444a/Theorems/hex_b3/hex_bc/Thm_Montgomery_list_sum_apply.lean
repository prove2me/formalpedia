-- Prove2me | Theorems.hex_b3.hex_bc.Thm_Montgomery_list_sum_apply
-- name    : Montgomery.list_sum_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:49:33.469144+00:00
-- url     : https://prove2.me/theorems/b3bc0616-56b3-4cee-96af-bafb94202c30
-- title:
--   Montgomery: list sum apply
-- statement:
--   The Montgomery construction uses the list sum apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Move.lean#L62-L66
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Move.lean#L62-L66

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

theorem Montgomery.list_sum_apply {α : Type*} (L : List α) (f : α → Finset V → ℝ) (K : Finset V) :
    (L.map f).sum K = (L.map fun x => f x K).sum := by sorry

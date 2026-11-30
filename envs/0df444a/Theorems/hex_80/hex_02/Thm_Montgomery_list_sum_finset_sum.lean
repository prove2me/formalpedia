-- Prove2me | Theorems.hex_80.hex_02.Thm_Montgomery_list_sum_finset_sum
-- name    : Montgomery.list_sum_finset_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:53:32.766259+00:00
-- url     : https://prove2.me/theorems/8002ca23-248c-4d3f-ab61-e977309c3e78
-- title:
--   Montgomery: list sum finset sum
-- statement:
--   The Montgomery construction uses the list sum finset sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Move.lean#L76-L80
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Move.lean#L76-L80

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

theorem Montgomery.list_sum_finset_sum {α β : Type*} (L : List α) (S : Finset β) (f : α → β → ℝ) :
    (L.map fun x => ∑ u ∈ S, f x u).sum = ∑ u ∈ S, (L.map fun x => f x u).sum := by sorry

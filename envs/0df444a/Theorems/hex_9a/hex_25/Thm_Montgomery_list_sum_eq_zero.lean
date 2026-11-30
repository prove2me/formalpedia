-- Prove2me | Theorems.hex_9a.hex_25.Thm_Montgomery_list_sum_eq_zero
-- name    : Montgomery.list_sum_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:53:19.035928+00:00
-- url     : https://prove2.me/theorems/9a254bc8-a4f0-465f-b451-83f4c330c159
-- title:
--   Montgomery: list sum eq zero
-- statement:
--   The Montgomery construction uses the list sum eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Move.lean#L82-L85
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Move.lean#L82-L85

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

theorem Montgomery.list_sum_eq_zero {α : Type*} {L : List α} {f : α → ℝ} (h : ∀ x ∈ L, f x = 0) :
    (L.map f).sum = 0 := by sorry

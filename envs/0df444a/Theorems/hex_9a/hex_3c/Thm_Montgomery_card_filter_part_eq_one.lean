-- Prove2me | Theorems.hex_9a.hex_3c.Thm_Montgomery_card_filter_part_eq_one
-- name    : Montgomery.card_filter_part_eq_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:51:51.630416+00:00
-- url     : https://prove2.me/theorems/9a3c3bd8-0977-4db6-8a65-4ffca269cf4c
-- title:
--   Montgomery: card filter part eq one
-- statement:
--   An `r`-clique of an `r`-partite graph has exactly one vertex in each part.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Basic.lean#L167-L181
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Basic.lean#L167-L181

module
public import Mathlib
public import Definitions.hex_ef.hex_6e.Def_Montgomery_Basic
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}

theorem Montgomery.card_filter_part_eq_one (hG : IsPartite G part) {K : Finset V}
    (hK : K ∈ G.cliqueFinset r) (i : Fin r) : #{x ∈ K | part x = i} = 1 := by sorry

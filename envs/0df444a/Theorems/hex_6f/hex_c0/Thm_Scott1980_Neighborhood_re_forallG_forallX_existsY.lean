-- Prove2me | Theorems.hex_6f.hex_c0.Thm_Scott1980_Neighborhood_re_forallG_forallX_existsY
-- name    : Scott1980.Neighborhood.re_forallG_forallX_existsY
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:44:15.321854+00:00
-- url     : https://prove2.me/theorems/6fc0da88-07c8-55ca-bb23-fe8d87373ed0
-- title:
--   Neighborhood: re forall G forall X exists Y
-- statement:
--   **Three nested bounded quantifiers preserve recursive enumerability.** If `R` is r.e. (in the
--   paired form `R g x y`) then so is `∀ g ∈ dl w.1, ∀ x ∈ dl w.2.1, ∃ y ∈ dl w.2.2, R g x y`. Built from
--   the bounded-`∃` lemma `bExists_decodeList_re` (Exercise 7.19) and the parameterised bounded-`∀` lemma
--   `REPred.forall_mem_decodeList₂`, layered with primitive-recursive re-indexings.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise721.lean#L178-L227
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise721.lean#L178-L227

import Definitions.hex_8e.hex_2f.Def_Scott1980_Neighborhood_Exercise719
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_fa.hex_c2.Def_Scott1980_Neighborhood_Exercise721
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β : Type*}

theorem Scott1980.Neighborhood.re_forallG_forallX_existsY {R : ℕ → ℕ → ℕ → Prop}
    (hR : REPred (fun s => R s.unpair.1 s.unpair.2.unpair.1 s.unpair.2.unpair.2)) :
    REPred (fun w => ∀ g ∈ decodeList w.unpair.1, ∀ x ∈ decodeList w.unpair.2.unpair.1,
      ∃ y ∈ decodeList w.unpair.2.unpair.2, R g x y) := by sorry

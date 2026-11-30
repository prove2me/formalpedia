-- Prove2me | Theorems.hex_9c.hex_11.Thm_Montgomery_total_single
-- name    : Montgomery.total_single
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:27:06.274947+00:00
-- url     : https://prove2.me/theorems/9c1132b2-e4a9-496a-a3ae-698a427109bf
-- title:
--   Montgomery: total single
-- statement:
--   The Montgomery construction uses the total single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Basic.lean#L124-L136
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Basic.lean#L124-L136

module
public import Mathlib
public import Definitions.hex_ef.hex_6e.Def_Montgomery_Basic
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem Montgomery.total_single (T : Finset V) :
    total r G (Pi.single T 1) = if T ∈ G.cliqueFinset r then 1 else 0 := by sorry

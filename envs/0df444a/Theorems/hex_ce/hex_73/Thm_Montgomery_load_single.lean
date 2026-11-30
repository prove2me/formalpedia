-- Prove2me | Theorems.hex_ce.hex_73.Thm_Montgomery_load_single
-- name    : Montgomery.load_single
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:26:29.498798+00:00
-- url     : https://prove2.me/theorems/ce7303c2-c23b-4693-9dda-4ca70ef5cdbb
-- title:
--   Montgomery: load single
-- statement:
--   The load of the indicator of one clique.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Basic.lean#L87-L101
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Basic.lean#L87-L101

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

theorem Montgomery.load_single (T : Finset V) (p q : V) :
    load r G (Pi.single T 1) p q =
      if T ∈ G.cliqueFinset r ∧ p ∈ T ∧ q ∈ T then 1 else 0 := by sorry

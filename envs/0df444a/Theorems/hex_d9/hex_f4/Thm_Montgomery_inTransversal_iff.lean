-- Prove2me | Theorems.hex_d9.hex_f4.Thm_Montgomery_inTransversal_iff
-- name    : Montgomery.inTransversal_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:53:30.382843+00:00
-- url     : https://prove2.me/theorems/d9f4982f-a0a3-481c-85e2-9c3e1ef6d6eb
-- title:
--   Montgomery: in Transversal iff
-- statement:
--   The Montgomery construction uses the in Transversal iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Move.lean#L87-L89
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Move.lean#L87-L89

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

theorem Montgomery.inTransversal_iff {j : Fin r} {w : Fin r → V} {u : V} :
    InTransversal j w u ↔ u ∈ (univ.erase j).image w := by sorry

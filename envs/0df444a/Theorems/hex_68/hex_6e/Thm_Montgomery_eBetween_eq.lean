-- Prove2me | Theorems.hex_68.hex_6e.Thm_Montgomery_eBetween_eq
-- name    : Montgomery.eBetween_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:03:58.219806+00:00
-- url     : https://prove2.me/theorems/686e56ca-2d08-4328-b6dd-5c568f66bf4f
-- title:
--   Montgomery: e Between eq
-- statement:
--   The Montgomery construction uses the e Between eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Main.lean#L37-L43
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Main.lean#L37-L43

module
public import Definitions.hex_c5.hex_66.Def_Montgomery_Clique
public import Definitions.hex_90.hex_63.Def_Montgomery_Main
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}

theorem Montgomery.eBetween_eq (i j : Fin r) :
    eBetween G part i j = ∑ v ∈ P part i, ∑ u ∈ P part j, if G.Adj v u then 1 else 0 := by sorry

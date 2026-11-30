-- Prove2me | Theorems.hex_d1.hex_c9.Thm_Montgomery_injOn_part_of_isClique
-- name    : Montgomery.injOn_part_of_isClique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:24:31.245237+00:00
-- url     : https://prove2.me/theorems/d1c9051c-04c9-5218-8d7d-0db7ffe4e0a1
-- title:
--   Montgomery: inj On part of is Clique
-- statement:
--   `part` is injective on a clique of a partite graph.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Basic.lean#L153-L157
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Basic.lean#L153-L157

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

theorem Montgomery.injOn_part_of_isClique (hG : IsPartite G part) {K : Finset V}
    (hK : G.IsClique (K : Set V)) : Set.InjOn part K := by sorry

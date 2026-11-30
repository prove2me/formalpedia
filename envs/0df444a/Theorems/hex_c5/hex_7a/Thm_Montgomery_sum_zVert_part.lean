-- Prove2me | Theorems.hex_c5.hex_7a.Thm_Montgomery_sum_zVert_part
-- name    : Montgomery.sum_zVert_part
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:37:28.585901+00:00
-- url     : https://prove2.me/theorems/c57a3b0e-9ccb-5ae3-8b6b-78fdb6a7301e
-- title:
--   Montgomery: sum z Vert part
-- statement:
--   The `r`-cliques are the cliques of `cl univ`, and each has one vertex in each part.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Counting.lean#L410-L419
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Counting.lean#L410-L419

module
public import Definitions.hex_ef.hex_6e.Def_Montgomery_Basic
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}

theorem Montgomery.sum_zVert_part (hG : IsPartite G part) (i : Fin r) :
    ∑ v ∈ P part i, zVert r G v = #(G.cliqueFinset r) := by sorry

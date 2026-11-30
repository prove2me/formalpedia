-- Prove2me | Theorems.hex_bb.hex_f9.Thm_Montgomery_sum_zPair_nbrIn
-- name    : Montgomery.sum_zPair_nbrIn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:14:11.583186+00:00
-- url     : https://prove2.me/theorems/bbf99973-84c4-4b2f-bb46-c0573f502f54
-- title:
--   Montgomery: sum z Pair nbr In
-- statement:
--   The cliques through `v` are counted by the cliques through the edges from `v` to part `i`.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Counting.lean#L384-L395
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Counting.lean#L384-L395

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

theorem Montgomery.sum_zPair_nbrIn (hG : IsPartite G part) {v : V} {i : Fin r} (hi : i ≠ part v) :
    ∑ u ∈ nbrIn G part v i, (zPair r G v u : ℝ) = zVert r G v := by sorry

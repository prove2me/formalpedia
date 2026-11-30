-- Prove2me | Theorems.hex_6c.hex_35.Thm_Montgomery_k_eq_sum_through
-- name    : Montgomery.k_eq_sum_through
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:32:11.014189+00:00
-- url     : https://prove2.me/theorems/6c35cc9d-048c-4cf0-aa37-9ca7aa553faa
-- title:
--   Montgomery: k eq sum through
-- statement:
--   Each clique of `cl I` has exactly one vertex in part `i ∈ I`.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Counting.lean#L176-L196
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Counting.lean#L176-L196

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

theorem Montgomery.k_eq_sum_through (hG : IsPartite G part) (I : Finset (Fin r)) {i : Fin r} (hi : i ∈ I) :
    k G part I = ∑ x ∈ P part i, #{K ∈ cl G part I | x ∈ K} := by sorry

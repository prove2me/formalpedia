-- Prove2me | Theorems.hex_5f.hex_6a.Thm_Montgomery_k_eq_sum_ext
-- name    : Montgomery.k_eq_sum_ext
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:12:31.831481+00:00
-- url     : https://prove2.me/theorems/5f6a2f48-2e55-4ad6-ae84-15c48b328486
-- title:
--   Montgomery: k eq sum ext
-- statement:
--   Each clique of `cl I` is a clique of `cl (I.erase i)` plus one vertex of part `i` adjacent to
--   all of it: `k_I = ∑_{K ∈ cl (I.erase i)} #(ext K i)`.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Counting.lean#L200-L214
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Counting.lean#L200-L214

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

theorem Montgomery.k_eq_sum_ext (hG : IsPartite G part) (I : Finset (Fin r)) {i : Fin r} (hi : i ∈ I) :
    k G part I = ∑ t ∈ cl G part (I.erase i), #(ext G part t i) := by sorry

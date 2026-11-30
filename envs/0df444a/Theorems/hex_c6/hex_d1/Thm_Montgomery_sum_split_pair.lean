-- Prove2me | Theorems.hex_c6.hex_d1.Thm_Montgomery_sum_split_pair
-- name    : Montgomery.sum_split_pair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:56:03.033869+00:00
-- url     : https://prove2.me/theorems/c6d1fb76-c3f5-4290-bfec-8e355a290de8
-- title:
--   Montgomery: sum split pair
-- statement:
--   Splitting off the terms at `p` and `q`.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/MoveAll.lean#L75-L94
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/MoveAll.lean#L75-L94

module
public import Definitions.hex_7d.hex_2a.Def_Montgomery_Move
public import Definitions.hex_01.hex_51.Def_Montgomery_MoveAll
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}

theorem Montgomery.sum_split_pair (S : Finset V) (f : V → ℝ) {p q : V} (hpq : p ≠ q) :
    ∑ w ∈ S, f w = ind (p ∈ S) * f p + ind (q ∈ S) * f q +
      ∑ w ∈ S with w ≠ p ∧ w ≠ q, f w := by sorry

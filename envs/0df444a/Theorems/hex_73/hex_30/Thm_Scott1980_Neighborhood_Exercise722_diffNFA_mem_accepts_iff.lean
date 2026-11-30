-- Prove2me | Theorems.hex_73.hex_30.Thm_Scott1980_Neighborhood_Exercise722_diffNFA_mem_accepts_iff
-- name    : Scott1980.Neighborhood.Exercise722.diffNFA_mem_accepts_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:44:07.984024+00:00
-- url     : https://prove2.me/theorems/73302e92-8a59-5957-8c36-05fa829efae1
-- title:
--   Exercise722: diff NFA mem accepts iff
-- statement:
--   **`diffNFA` accepts exactly `denote e₁ \ denote e₂`.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Equiv.lean#L296-L312
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Equiv.lean#L296-L312

import Definitions.hex_0c.hex_5b.Def_Scott1980_Neighborhood_Exercise722Decide
import Definitions.hex_ae.hex_f5.Def_Scott1980_Neighborhood_Exercise722Equiv
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open scoped Computability
open Sum Set

theorem Scott1980.Neighborhood.Exercise722.diffNFA_mem_accepts_iff (e1 e2 : SExpr) (w : List Bool) :
    w ∈ (diffNFA e1 e2).accepts ↔ w ∈ denote e1 ∧ w ∉ denote e2 := by sorry

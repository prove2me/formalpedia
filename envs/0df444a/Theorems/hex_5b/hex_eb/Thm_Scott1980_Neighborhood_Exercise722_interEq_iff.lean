-- Prove2me | Theorems.hex_5b.hex_eb.Thm_Scott1980_Neighborhood_Exercise722_interEq_iff
-- name    : Scott1980.Neighborhood.Exercise722.interEq_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:36:33.764159+00:00
-- url     : https://prove2.me/theorems/5beb728a-72ec-551d-ab84-cf1326102e20
-- title:
--   Exercise722: inter Eq iff
-- statement:
--   **Definition 7.1(i), syntactically**, is *exactly language equivalence on `SExpr`*:
--   `Xₙ ∩ Xₘ = X_k ↔ denote (cap eₙ eₘ) = denote e_k`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Regular.lean#L232-L234
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Regular.lean#L232-L234

import Definitions.hex_b3.hex_ca.Def_Scott1980_Neighborhood_Exercise722
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722

theorem Scott1980.Neighborhood.Exercise722.interEq_iff (a b k : SExpr) :
    denote a ∩ denote b = denote k ↔ denote (.cap a b) = denote k := by sorry

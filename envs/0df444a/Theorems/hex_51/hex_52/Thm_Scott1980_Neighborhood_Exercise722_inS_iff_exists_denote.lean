-- Prove2me | Theorems.hex_51.hex_52.Thm_Scott1980_Neighborhood_Exercise722_inS_iff_exists_denote
-- name    : Scott1980.Neighborhood.Exercise722.inS_iff_exists_denote
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:47:32.753568+00:00
-- url     : https://prove2.me/theorems/5152006f-67e7-5836-8593-677f10e4c67e
-- title:
--   Exercise722: in S iff exists denote
-- statement:
--   **Characterization of `S` as the regular events of this fragment.** A language `X` is in `S`
--   exactly when it is the *non-empty* denotation of some `Σ`/`{σ}`/`·`/`∩` expression. This is the
--   precise content of Scott's "the sets in `S` are each regular events".
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Regular.lean#L171-L178
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Regular.lean#L171-L178

import Definitions.hex_b3.hex_ca.Def_Scott1980_Neighborhood_Exercise722
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722

theorem Scott1980.Neighborhood.Exercise722.inS_iff_exists_denote {X : Set (List Bool)} :
    InS X ↔ ∃ e : SExpr, denote e = X ∧ X.Nonempty := by sorry

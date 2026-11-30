-- Prove2me | Theorems.hex_67.hex_fe.Thm_Scott1980_Neighborhood_Exercise421_addIso_apply
-- name    : Scott1980.Neighborhood.Exercise421.addIso_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:27:58.113471+00:00
-- url     : https://prove2.me/theorems/67fe1982-d0cf-5c44-b391-3647a0741998
-- title:
--   Exercise421: add Iso apply
-- statement:
--   The isomorphism is given by addition: `addIso m n = m + n`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise421.lean#L154-L154
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise421.lean#L154-L154

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Tactic
import Definitions.hex_08.hex_76.Def_Scott1980_Neighborhood_Exercise421
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise421
open Scott1980.Neighborhood.Exercise414

theorem Scott1980.Neighborhood.Exercise421.addIso_apply (m n : ℕ) : (addIso m n : ℕ) = m + n := by sorry

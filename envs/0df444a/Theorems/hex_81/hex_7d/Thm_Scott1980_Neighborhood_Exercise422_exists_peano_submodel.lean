-- Prove2me | Theorems.hex_81.hex_7d.Thm_Scott1980_Neighborhood_Exercise422_exists_peano_submodel
-- name    : Scott1980.Neighborhood.Exercise422.exists_peano_submodel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:59:27.218717+00:00
-- url     : https://prove2.me/theorems/817d978d-37f2-5532-a799-fd8cb9d91e4a
-- title:
--   Exercise422: exists peano submodel
-- statement:
--   **Exercise 4.22 (Scott 1981, PRG-19).** *Yes:* whenever `N*` satisfies (i) and (ii), there is a
--   subset `N ⊆ N*` (carrying the inherited structure) satisfying (i), (ii), and (iii).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise422.lean#L118-L120
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise422.lean#L118-L120

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Definitions.hex_27.hex_5f.Def_Scott1980_Neighborhood_Theorem46
import Definitions.hex_d2.hex_c6.Def_Scott1980_Neighborhood_Exercise422
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise422
open Scott1980.Neighborhood Scott1980.Neighborhood.Exercise414
variable {M : Type*} (zero : M) (succ : M → M)

theorem Scott1980.Neighborhood.Exercise422.exists_peano_submodel (hzero : ∀ n, zero ≠ succ n) (hinj : Function.Injective succ) :
    Nonempty (PeanoModel (Nat' zero succ)) := by sorry

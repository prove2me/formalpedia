-- Prove2me | Theorems.hex_d0.hex_6c.Thm_NRR_FoxNeuwirth_coordinateMean_weights
-- name    : NRR.FoxNeuwirth.coordinateMean_weights
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:21:04.84439+00:00
-- url     : https://prove2.me/theorems/d06c0569-421a-5c51-8db7-47ba85a58e57
-- title:
--   Fox Neuwirth: coordinate Mean weights
-- statement:
--   Mean of any point of the standard simplex.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ReferenceZero.lean#L52-L55
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ReferenceZero.lean#L52-L55

import Mathlib.GroupTheory.SpecificGroups.Alternating
import Definitions.hex_48.hex_49.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopCellModel
import Definitions.hex_7e.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceZero
set_option autoImplicit true
open NRR
open scoped BigOperators
variable {p : Nat}
open NRR.FoxNeuwirth

theorem NRR.FoxNeuwirth.coordinateMean_weights
    (hp : Nat.Prime p) (w : FoxNeuwirthWeights p) :
    coordinateMean hp.pos w.1 = 1 / (p : Real) := by sorry

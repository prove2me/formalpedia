-- Prove2me | Theorems.hex_86.hex_8b.Thm_NRR_FoxNeuwirth_referenceSignedOrbitCount_ne_zero
-- name    : NRR.FoxNeuwirth.referenceSignedOrbitCount_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:20:45.101614+00:00
-- url     : https://prove2.me/theorems/868b2110-03a8-5423-974c-f41b4e6e8d93
-- title:
--   Fox Neuwirth: reference Signed Orbit Count ne zero
-- statement:
--   The signed reference orbit count is nonzero modulo `p`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ReferenceZero.lean#L174-L183
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ReferenceZero.lean#L174-L183

import Mathlib.GroupTheory.SpecificGroups.Alternating
import Definitions.hex_48.hex_49.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopCellModel
import Definitions.hex_7e.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceZero
set_option autoImplicit true
open NRR
open scoped BigOperators
variable {p : Nat}
open NRR.FoxNeuwirth

theorem NRR.FoxNeuwirth.referenceSignedOrbitCount_ne_zero
    (hp : Nat.Prime p) :
    referenceSignedOrbitCount hp ≠ 0 := by sorry

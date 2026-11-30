-- Prove2me | Theorems.hex_b2.hex_34.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPLPositiveRay_positiveReferenceStableTheorem
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPLPositiveRay.positiveReferenceStableTheorem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:32:37.638372+00:00
-- url     : https://prove2.me/theorems/b234d3df-c7ea-58ac-b788-d51f6b6f0ac5
-- title:
--   Equivariant PLPositive Ray: positive Reference Stable Theorem
-- statement:
--   The positive-reference stability theorem is discharged by the explicit level-zero map.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableObstructionCount.lean#L178-L180
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableObstructionCount.lean#L178-L180

import Definitions.hex_c6.hex_e7.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceZeroFreeMaps
import Definitions.hex_13.hex_ac.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismStableRelativeBoundary
import Definitions.hex_d0.hex_72.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableObstructionCount
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open Geometry
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPLPositiveRay
variable {p : Nat}
open EquivariantCoordinateHomotopy
open EquivariantPrismStableRelativeBoundary
open RefinedAffineMap

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPLPositiveRay.positiveReferenceStableTheorem : PositiveReferenceStableTheorem := by sorry

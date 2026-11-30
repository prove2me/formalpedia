-- Prove2me | Theorems.hex_63.hex_6c.Thm_NRR_FoxNeuwirthOrderComplex_ReferenceAffineOrbitCount_mapAt_zero_value_toSimplex
-- name    : NRR.FoxNeuwirthOrderComplex.ReferenceAffineOrbitCount.mapAt_zero_value_toSimplex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:07:03.304862+00:00
-- url     : https://prove2.me/theorems/636c1cea-7b97-5a61-9dec-cdfeff436dfd
-- title:
--   Reference Affine Orbit Count: map At zero value to Simplex
-- statement:
--   At parameter zero, the top vertex is zero and all earlier vertices are block-difference
--   vectors.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ReferenceAffineOrbitCount.lean#L694-L706
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ReferenceAffineOrbitCount.lean#L694-L706

import Mathlib.GroupTheory.Index
import Mathlib.Topology.Algebra.Order.Support
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Definitions.hex_c8.hex_20.Def_NRR_PrimePolyhedron_FoxNeuwirth_PrimeOrbitCycle
import Definitions.hex_7e.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceZero
import Definitions.hex_66.hex_51.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceAffineOrbitCount
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
open NRR
open scoped BigOperators Matrix
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.ReferenceAffineOrbitCount
open MaximalFlagCode TopFlagSubdivision PrimeOrbitCycle

theorem NRR.FoxNeuwirthOrderComplex.ReferenceAffineOrbitCount.mapAt_zero_value_toSimplex
    (hp : Nat.Prime p) (z : Code p)
    (i : Fin (p - 1 + 1)) (r : Fin (p - 1)) :
    (mapAt hp 0).vertexValue (toSimplex hp z i) r =
      if i.1 = p - 1 then 0
      else (blockDifference hp (toSimplex hp z i) r : Real) := by sorry

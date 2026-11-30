-- Prove2me | Theorems.hex_88.hex_fb.Thm_NRR_FoxNeuwirthOrderComplex_ReferenceAffineOrbitCount_zero_barycentric_unique
-- name    : NRR.FoxNeuwirthOrderComplex.ReferenceAffineOrbitCount.zero_barycentric_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:03:23.021233+00:00
-- url     : https://prove2.me/theorems/88fb62be-b2c7-5f0f-bd30-9ca37d91b92c
-- title:
--   Reference Affine Orbit Count: zero barycentric unique
-- statement:
--   On a regular affine simplex, barycentric coordinates of a zero are unique, even before
--   requiring positivity of every coordinate.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ReferenceAffineOrbitCount.lean#L920-L954
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ReferenceAffineOrbitCount.lean#L920-L954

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

theorem NRR.FoxNeuwirthOrderComplex.ReferenceAffineOrbitCount.zero_barycentric_unique
    (hp : Nat.Prime p) (s : Simplex p (p - 1))
    (w v : StandardSimplex (p - 1))
    (hw : ∀ r, (referenceMap hp).value s w r = 0)
    (hv : ∀ r, (referenceMap hp).value s v r = 0) :
    w = v := by sorry

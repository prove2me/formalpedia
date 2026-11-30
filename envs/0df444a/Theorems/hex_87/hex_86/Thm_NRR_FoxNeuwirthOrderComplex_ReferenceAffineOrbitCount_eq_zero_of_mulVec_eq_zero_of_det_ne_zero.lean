-- Prove2me | Theorems.hex_87.hex_86.Thm_NRR_FoxNeuwirthOrderComplex_ReferenceAffineOrbitCount_eq_zero_of_mulVec_eq_zero_of_det_ne_zero
-- name    : NRR.FoxNeuwirthOrderComplex.ReferenceAffineOrbitCount.eq_zero_of_mulVec_eq_zero_of_det_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:03:16.171581+00:00
-- url     : https://prove2.me/theorems/8786d5e5-8f2b-5ed7-a6da-014a4de0e12a
-- title:
--   Reference Affine Orbit Count: eq zero of mul Vec eq zero of det ne zero
-- statement:
--   A square real matrix with nonzero determinant has trivial `mulVec` kernel.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ReferenceAffineOrbitCount.lean#L911-L916
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ReferenceAffineOrbitCount.lean#L911-L916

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

theorem NRR.FoxNeuwirthOrderComplex.ReferenceAffineOrbitCount.eq_zero_of_mulVec_eq_zero_of_det_ne_zero
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n Real) (hdet : Matrix.det A ≠ 0)
    {v : n → Real} (hmul : A *ᵥ v = 0) : v = 0 := by sorry

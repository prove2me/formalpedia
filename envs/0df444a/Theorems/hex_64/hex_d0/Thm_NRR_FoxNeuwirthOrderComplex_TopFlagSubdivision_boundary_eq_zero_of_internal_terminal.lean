-- Prove2me | Theorems.hex_64.hex_d0.Thm_NRR_FoxNeuwirthOrderComplex_TopFlagSubdivision_boundary_eq_zero_of_internal_terminal
-- name    : NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision.boundary_eq_zero_of_internal_terminal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:42:39.946895+00:00
-- url     : https://prove2.me/theorems/64d0bb79-55a1-5cf8-9483-92c057e12b39
-- title:
--   Top Flag Subdivision: boundary eq zero of internal terminal
-- statement:
--   Internal and terminal cancellation imply that the concrete flag chain is a cycle.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/TopFlagSubdivision.lean#L116-L130
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/TopFlagSubdivision.lean#L116-L130

import Definitions.hex_5e.hex_32.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopIncidenceComplex
import Definitions.hex_77.hex_58.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexChain
import Mathlib.LinearAlgebra.Matrix.Permutation
import Definitions.hex_f0.hex_87.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagSubdivision
set_option autoImplicit true
open NRR
open scoped BigOperators
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision

theorem NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision.boundary_eq_zero_of_internal_terminal
    (hp : Nat.Prime p)
    (hint : InternalCancellation hp)
    (hterminal : TerminalCancellation hp) :
    boundary hp = 0 := by sorry

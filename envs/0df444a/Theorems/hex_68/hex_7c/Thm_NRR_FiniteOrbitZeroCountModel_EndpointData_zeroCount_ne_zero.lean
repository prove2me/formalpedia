-- Prove2me | Theorems.hex_68.hex_7c.Thm_NRR_FiniteOrbitZeroCountModel_EndpointData_zeroCount_ne_zero
-- name    : NRR.FiniteOrbitZeroCountModel.EndpointData.zeroCount_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:35:12.330282+00:00
-- url     : https://prove2.me/theorems/687c143e-50d1-51f6-b627-10510560a01c
-- title:
--   Endpoint Data: zero Count ne zero
-- statement:
--   Every regular affine endpoint connected to the reference index by an admissible finite
--   homotopy has nonzero orbit zero count.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/FiniteAffineZeroCount.lean#L298-L303
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/FiniteAffineZeroCount.lean#L298-L303

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Definitions.hex_77.hex_58.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexChain
import Definitions.hex_7e.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceZero
import Definitions.hex_ad.hex_20.Def_NRR_PrimePolyhedron_FiniteCells
import Definitions.hex_79.hex_68.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteAffineZeroCount
set_option autoImplicit true
open NRR
open scoped BigOperators
variable {R : Type*} [CommRing R]
attribute [instance] FiniteIncidenceCycle.topCellFintype
attribute [instance] FiniteIncidenceCycle.topCellDecidableEq
attribute [instance] FiniteIncidenceCycle.facetFintype
attribute [instance] FiniteIncidenceCycle.facetDecidableEq
open NRR.FiniteOrbitZeroCountModel
variable {p : Nat} {hp : Nat.Prime p}
open NRR.FiniteOrbitZeroCountModel.EndpointData

theorem NRR.FiniteOrbitZeroCountModel.EndpointData.zeroCount_ne_zero
    {M : FiniteOrbitZeroCountModel hp} (D : M.EndpointData) :
    M.cycle.zeroCount D.index ≠ 0 := by sorry

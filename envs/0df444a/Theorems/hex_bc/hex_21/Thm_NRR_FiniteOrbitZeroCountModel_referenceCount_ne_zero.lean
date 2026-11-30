-- Prove2me | Theorems.hex_bc.hex_21.Thm_NRR_FiniteOrbitZeroCountModel_referenceCount_ne_zero
-- name    : NRR.FiniteOrbitZeroCountModel.referenceCount_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:35:43.637601+00:00
-- url     : https://prove2.me/theorems/bc2163f4-76cf-543d-9229-22777143a40e
-- title:
--   Finite Orbit Zero Count Model: reference Count ne zero
-- statement:
--   The reference orbit count of the finite affine model is nonzero modulo the prime.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/FiniteAffineZeroCount.lean#L275-L278
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/FiniteAffineZeroCount.lean#L275-L278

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

theorem NRR.FiniteOrbitZeroCountModel.referenceCount_ne_zero (M : FiniteOrbitZeroCountModel hp) :
    M.cycle.zeroCount M.referenceIndex ≠ 0 := by sorry

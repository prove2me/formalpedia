-- Prove2me | Theorems.hex_50.hex_5e.Thm_NRR_FiniteIncidenceCycle_IndexHomotopy_zeroCount_ne_zero
-- name    : NRR.FiniteIncidenceCycle.IndexHomotopy.zeroCount_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:35:26.119095+00:00
-- url     : https://prove2.me/theorems/505ee67f-0e9f-5779-a95d-d3b2451b52c6
-- title:
--   Index Homotopy: zero Count ne zero
-- statement:
--   Nonvanishing transports across an admissible finite homotopy.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/FiniteAffineZeroCount.lean#L129-L134
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/FiniteAffineZeroCount.lean#L129-L134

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
open NRR.FiniteIncidenceCycle
variable (C : FiniteIncidenceCycle R)
open NRR.FiniteIncidenceCycle.IndexHomotopy
variable {C : FiniteIncidenceCycle R}
variable {index₀ index₁ : C.TopCell → R}

theorem NRR.FiniteIncidenceCycle.IndexHomotopy.zeroCount_ne_zero
    (H : C.IndexHomotopy index₀ index₁)
    (h₀ : C.zeroCount index₀ ≠ 0) :
    C.zeroCount index₁ ≠ 0 := by sorry

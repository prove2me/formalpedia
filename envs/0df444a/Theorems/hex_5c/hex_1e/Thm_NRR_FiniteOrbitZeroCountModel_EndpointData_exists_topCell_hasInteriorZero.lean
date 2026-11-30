-- Prove2me | Theorems.hex_5c.hex_1e.Thm_NRR_FiniteOrbitZeroCountModel_EndpointData_exists_topCell_hasInteriorZero
-- name    : NRR.FiniteOrbitZeroCountModel.EndpointData.exists_topCell_hasInteriorZero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:35:43.517066+00:00
-- url     : https://prove2.me/theorems/5c1e06b7-3c9d-5a50-9654-f439913324a0
-- title:
--   Endpoint Data: exists top Cell has Interior Zero
-- statement:
--   A nonzero finite orbit count produces an orbit representative simplex containing a
--   relative-interior zero of the affine endpoint map.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/FiniteAffineZeroCount.lean#L357-L365
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/FiniteAffineZeroCount.lean#L357-L365

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Definitions.hex_77.hex_58.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexChain
import Definitions.hex_7e.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceZero
import Definitions.hex_ad.hex_20.Def_NRR_PrimePolyhedron_FiniteCells
import Definitions.hex_79.hex_68.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteAffineZeroCount
set_option autoImplicit true
open NRR
open NRR.FiniteOrbitZeroCountModel
variable {p : Nat} {hp : Nat.Prime p}
open NRR.FiniteOrbitZeroCountModel.EndpointData

theorem NRR.FiniteOrbitZeroCountModel.EndpointData.exists_topCell_hasInteriorZero
    {M : FiniteOrbitZeroCountModel hp} (D : M.EndpointData) :
    ∃ c : M.cycle.TopCell,
      D.map.HasInteriorZero (M.topSimplex c) := by sorry

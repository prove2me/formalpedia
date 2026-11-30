-- Prove2me | Theorems.hex_b0.hex_1c.Thm_NRR_FoxNeuwirthOrderComplex_AffineVertexMap_hasInteriorZero_of_localZeroIndex_ne_zero
-- name    : NRR.FoxNeuwirthOrderComplex.AffineVertexMap.hasInteriorZero_of_localZeroIndex_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:35:26.93144+00:00
-- url     : https://prove2.me/theorems/b01c90c3-391f-5dc6-aac0-03aacf2739b1
-- title:
--   Affine Vertex Map: has Interior Zero of local Zero Index ne zero
-- statement:
--   A nonzero local affine index certifies a relative-interior zero.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/FiniteAffineZeroCount.lean#L337-L344
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/FiniteAffineZeroCount.lean#L337-L344

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Definitions.hex_77.hex_58.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexChain
import Definitions.hex_7e.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceZero
import Definitions.hex_ad.hex_20.Def_NRR_PrimePolyhedron_FiniteCells
import Definitions.hex_79.hex_68.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteAffineZeroCount
set_option autoImplicit true
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.AffineVertexMap
variable {p d : Nat}

theorem NRR.FoxNeuwirthOrderComplex.AffineVertexMap.hasInteriorZero_of_localZeroIndex_ne_zero
    (f : AffineVertexMap p d) (s : Simplex p d)
    (hindex : f.localZeroIndex s ≠ 0) :
    f.HasInteriorZero s := by sorry

-- Prove2me | Theorems.hex_7c.hex_33.Thm_NRR_FoxNeuwirthOrderComplex_RefinedAffineMap_segment_zero
-- name    : NRR.FoxNeuwirthOrderComplex.RefinedAffineMap.segment_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:09:22.430176+00:00
-- url     : https://prove2.me/theorems/7c3338d7-27c1-5855-9f72-7cf0b9261425
-- title:
--   Refined Affine Map: segment zero
-- statement:
--   The Refined Affine Map construction uses the segment zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedAffineMap.lean#L133-L135
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedAffineMap.lean#L133-L135

import Definitions.hex_17.hex_bb.Def_NRR_PrimePolyhedron_FoxNeuwirth_SubdivisionCharts
import Definitions.hex_66.hex_51.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceAffineOrbitCount
import Definitions.hex_8d.hex_66.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffinePrismObstruction
import Definitions.hex_4f.hex_46.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionOperator
import Definitions.hex_c2.hex_83.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedAffineMap
set_option autoImplicit true
open NRR
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.RefinedAffineMap
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.RefinedAffineMap.segment_zero (F G : ContinuousCoordinateMap p) : segment F G 0 = F := by sorry

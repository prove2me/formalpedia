-- Prove2me | Theorems.hex_ad.hex_90.Thm_NRR_FoxNeuwirthOrderComplex_childPositiveIndex_right_eq_deviationIndex
-- name    : NRR.FoxNeuwirthOrderComplex.childPositiveIndex_right_eq_deviationIndex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:08:05.12346+00:00
-- url     : https://prove2.me/theorems/ad9027bd-e997-5bf7-84bd-fb36da5026eb
-- title:
--   Fox Neuwirth Order Complex: child Positive Index right eq deviation Index
-- statement:
--   At the upper endpoint, the positive-index cochain is the ordinary deviation-index cochain.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePrismObstruction.lean#L354-L367
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePrismObstruction.lean#L354-L367

import Definitions.hex_66.hex_51.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceAffineOrbitCount
import Definitions.hex_30.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexRealization
import Definitions.hex_3d.hex_07.Def_NRR_PrimeRefinement_ProjectedZeroSet
import Definitions.hex_8d.hex_66.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffinePrismObstruction
set_option autoImplicit true
open NRR
open scoped BigOperators
open Geometry
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex

theorem NRR.FoxNeuwirthOrderComplex.childPositiveIndex_right_eq_deviationIndex
    {K : Geometry.ConvexBody Plane} {A : Real}
    (hp : Nat.Prime p) (hA : 0 < A)
    (phi : NiceMV (BodySpace K (A / (p : Real))))
    (C : BodySpace K A) :
    AffinePrismObstruction.positiveIndex hp
      (childCoordinateVertexMap hp hA phi (C, SignedInterval.right)) =
      fun q =>
        ((childCoordinateVertexMap hp hA phi
          (C, SignedInterval.right)).deviation hp).localZeroIndex
            (ReferenceAffineOrbitCount.topRepr hp q) := by sorry

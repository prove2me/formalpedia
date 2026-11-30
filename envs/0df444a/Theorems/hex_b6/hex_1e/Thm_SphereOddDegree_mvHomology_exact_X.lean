-- Prove2me | Theorems.hex_b6.hex_1e.Thm_SphereOddDegree_mvHomology_exact_X
-- name    : SphereOddDegree.mvHomology_exact_X
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:02:17.593247+00:00
-- url     : https://prove2.me/theorems/b61efded-9230-50b1-80ba-86baf4893b32
-- title:
--   Sphere Odd Degree: mv Homology exact X
-- statement:
--   **Exactness at `H_n(C_*^{U,V}(X))`** in the Mayer–Vietoris sequence:
--   `H_n(U) ⊕ H_n(V) → H_n(C_*^{U,V}(X)) →(δ) H_{n-1}(U ∩ V)`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/MayerVietoris.lean#L120-L125
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/MayerVietoris.lean#L120-L125

import Definitions.hex_20.hex_dc.Def_NRR_OddSphereDegree_AlgebraicTopology_MayerVietorisSES
import Mathlib
import Definitions.hex_5b.hex_c2.Def_NRR_OddSphereDegree_AlgebraicTopology_MayerVietoris
set_option autoImplicit true
open CategoryTheory Limits TopologicalSpace ShortComplex
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
open Classical
variable (R : Type) [CommRing R] {X : TopCat.{0}}

theorem SphereOddDegree.mvHomology_exact_X (U V : Opens X) (hUV : U ⊔ V = ⊤)
    (i j : ℕ) (hij : (ComplexShape.down ℕ).Rel i j) :
    (ShortComplex.mk (HomologicalComplex.homologyMap (mvShortComplex R U V hUV).g i)
      ((mvShortExact R U V hUV).δ i j hij)
      ((mvShortExact R U V hUV).comp_δ i j hij)).Exact := by sorry

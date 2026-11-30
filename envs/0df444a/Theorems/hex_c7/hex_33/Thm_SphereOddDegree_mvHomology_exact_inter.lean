-- Prove2me | Theorems.hex_c7.hex_33.Thm_SphereOddDegree_mvHomology_exact_inter
-- name    : SphereOddDegree.mvHomology_exact_inter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:02:00.59806+00:00
-- url     : https://prove2.me/theorems/c733aea8-b842-5bda-ae22-b1fa1bc8a696
-- title:
--   Sphere Odd Degree: mv Homology exact inter
-- statement:
--   **Exactness at `H_n(U ∩ V)`** in the Mayer–Vietoris sequence:
--   `H_n(C_*^{U,V}(X)) →(δ) H_{n-1}(U ∩ V) →(incl) H_{n-1}(U) ⊕ H_{n-1}(V)`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/MayerVietoris.lean#L102-L107
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/MayerVietoris.lean#L102-L107

import Definitions.hex_20.hex_dc.Def_NRR_OddSphereDegree_AlgebraicTopology_MayerVietorisSES
import Mathlib
import Definitions.hex_5b.hex_c2.Def_NRR_OddSphereDegree_AlgebraicTopology_MayerVietoris
set_option autoImplicit true
open CategoryTheory Limits TopologicalSpace ShortComplex
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
open Classical
variable (R : Type) [CommRing R] {X : TopCat.{0}}

theorem SphereOddDegree.mvHomology_exact_inter (U V : Opens X) (hUV : U ⊔ V = ⊤)
    (i j : ℕ) (hij : (ComplexShape.down ℕ).Rel i j) :
    (ShortComplex.mk ((mvShortExact R U V hUV).δ i j hij)
      (HomologicalComplex.homologyMap (mvShortComplex R U V hUV).f j)
      ((mvShortExact R U V hUV).δ_comp i j hij)).Exact := by sorry

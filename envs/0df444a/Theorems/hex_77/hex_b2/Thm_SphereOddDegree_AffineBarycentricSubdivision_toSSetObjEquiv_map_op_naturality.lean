-- Prove2me | Theorems.hex_77.hex_b2.Thm_SphereOddDegree_AffineBarycentricSubdivision_toSSetObjEquiv_map_op_naturality
-- name    : SphereOddDegree.AffineBarycentricSubdivision.toSSetObjEquiv_map_op_naturality
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:25:43.580294+00:00
-- url     : https://prove2.me/theorems/77b26af5-228d-5d69-b587-ac242836b49a
-- title:
--   Affine Barycentric Subdivision: to SSet Obj Equiv map op naturality
-- statement:
--   **Naturality of `TopCat.toSSetObjEquiv`.** Applying the simplicial-set map
--   `(toSSet.obj X).map g.op` corresponds, under `toSSetObjEquiv`, to precomposition
--   with the topological realization `toTop₀.map g` of the simplex-category morphism
--   `g`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricBoundaryCancellation.lean#L68-L77
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricBoundaryCancellation.lean#L68-L77

import Definitions.hex_4f.hex_46.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionOperator
import Definitions.hex_76.hex_92.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineInternalSwapFace
import Definitions.hex_9f.hex_72.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignAdjacentSwap
import Definitions.hex_ac.hex_88.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineLastFaceIdentity
import Definitions.hex_b1.hex_e0.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignLastFaceFinished
import Definitions.hex_8a.hex_3e.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricFiniteCancellation
import Mathlib
import Definitions.hex_46.hex_1a.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricBoundaryCancellation
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.toSSetObjEquiv_map_op_naturality (X : TopCat.{0}) (n m : ℕ)
    (g : (⦋n⦌ : SimplexCategory) ⟶ ⦋m⦌)
    (σ : (TopCat.toSSet.obj X).obj (Opposite.op (⦋m⦌ : SimplexCategory))) :
    (TopCat.toSSetObjEquiv X (Opposite.op (⦋n⦌ : SimplexCategory)))
        ((TopCat.toSSet.obj X).map g.op σ)
      = (TopCat.toSSetObjEquiv X (Opposite.op (⦋m⦌ : SimplexCategory)) σ).comp
          (SimplexCategory.toTop₀.map g).hom := by sorry

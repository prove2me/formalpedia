-- Prove2me | Theorems.hex_af.hex_56.Thm_SphereOddDegree_AffineBarycentricSubdivision_singularBoundary_chainGenerator_formula
-- name    : SphereOddDegree.AffineBarycentricSubdivision.singularBoundary_chainGenerator_formula
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:38:06.783204+00:00
-- url     : https://prove2.me/theorems/af56e8c2-8779-513f-8d08-32ce6a570290
-- title:
--   Affine Barycentric Subdivision: singular Boundary chain Generator formula
-- statement:
--   **Singular boundary on a generator.** The differential `∂` of the singular
--   chain complex acts on a basis chain `[σ]` by the classical alternating sum over
--   boundary faces:
--   ```text
--   ∂[σ] = ∑_i (-1)^i [σ ∘ δ_i].
--   ```
--   This is the concrete face/sign formula in the library's actual singular-chain
--   API; it is `AlternatingFaceMapComplex.obj_d_eq` specialised to the singular
--   simplicial module, with the integer signs `(-1)^i` interpreted in `R`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionOperator.lean#L229-L249
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionOperator.lean#L229-L249

import Definitions.hex_e9.hex_b3.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineBarycentricSubdivision
import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Definitions.hex_12.hex_84.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyChainMap
import Definitions.hex_4f.hex_46.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionOperator
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.singularBoundary_chainGenerator_formula (R : Type) [CommRing R] (X : TopCat.{0})
    (n : ℕ) (σ : singularSimplices X (n + 1)) :
    (singularBoundary R X n).hom (chainGenerator R X (n + 1) σ)
      = ∑ i : Fin (n + 2),
          ((-1 : R) ^ i.val) • chainGenerator R X n (AlexanderWhitney.faceSimplex X n i σ) := by sorry

-- Prove2me | Theorems.hex_6f.hex_f7.Thm_P2M_SphereOddDegree_AffineBarycentricSubdivision_singularBoundary_sigma___formula_3dc8fc09eb7a
-- name    : P2M_SphereOddDegree_AffineBarycentricSubdivision_singularBoundary_sigma___formula_3dc8fc09eb7a
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:13:11.788411+00:00
-- url     : https://prove2.me/theorems/6ff7ef55-d77b-58f4-b689-7184026f4b42
-- title:
--   P2 M Sphere Odd Degree Affine Barycentric Subdivision singular Boundary sigma   formula 3dc8fc09eb7a: P2 M Sphere Odd Degree Affine Barycentric Subdivision singular Boundary sigma   formula 3dc8fc09eb
-- statement:
--   **Coproduct-injection boundary formula.** Pre-composing the coproduct
--   injection of a basis simplex `σ` with the singular differential yields the
--   alternating sum of the coproduct injections of the boundary faces of `σ`:
--   `Sigma.ι σ ≫ ∂ = ∑ i (-1)^i • Sigma.ι (faceSimplex … i σ)`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionOperator.lean#L211-L218
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionOperator.lean#L211-L218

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

theorem P2M_SphereOddDegree_AffineBarycentricSubdivision_singularBoundary_sigma___formula_3dc8fc09eb7a (R : Type) [CommRing R] (X : TopCat.{0}) (n : ℕ)
    (σ : singularSimplices X (n + 1)) :
    Sigma.ι (fun (_ : singularSimplices X (n + 1)) => ModuleCat.of R R) σ
        ≫ singularBoundary R X n
      = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
          Sigma.ι (fun (_ : singularSimplices X n) => ModuleCat.of R R)
            (AlexanderWhitney.faceSimplex X n i σ) := by sorry

alias «SphereOddDegree».«AffineBarycentricSubdivision».«singularBoundary_sigma_ι_formula» := P2M_SphereOddDegree_AffineBarycentricSubdivision_singularBoundary_sigma___formula_3dc8fc09eb7a

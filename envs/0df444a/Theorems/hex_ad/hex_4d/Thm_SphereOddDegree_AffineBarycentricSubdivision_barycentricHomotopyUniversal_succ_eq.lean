-- Prove2me | Theorems.hex_ad.hex_4d.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricHomotopyUniversal_succ_eq
-- name    : SphereOddDegree.AffineBarycentricSubdivision.barycentricHomotopyUniversal_succ_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:09:52.296159+00:00
-- url     : https://prove2.me/theorems/ad4d632b-024d-5947-9eda-2037810a9a0e
-- title:
--   Affine Barycentric Subdivision: barycentric Homotopy Universal succ eq
-- statement:
--   The Affine Barycentric Subdivision construction uses the barycentric Homotopy Universal succ eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionHomotopyFormula.lean#L150-L160
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionHomotopyFormula.lean#L150-L160

import Definitions.hex_50.hex_27.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainMap
import Definitions.hex_5b.hex_4f.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyOperator
import Mathlib
import Definitions.hex_65.hex_e3.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyFormula
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.barycentricHomotopyUniversal_succ_eq (R : Type) [CommRing R] (m : ℕ) :
    barycentricHomotopyUniversal R (m+1)
      = (coneLinearMap R (m + 1) (m + 1) (deltaBarycenter (m + 1))).hom
          (chainGenerator R (TopCat.of (Delta (m + 1))) (m + 1) (stdSimplexIdSingularSimplex (m + 1))
            - (barycentricSubdivisionLinearMap R (TopCat.of (Delta (m + 1))) (m + 1)).hom
                (chainGenerator R (TopCat.of (Delta (m + 1))) (m + 1)
                  (stdSimplexIdSingularSimplex (m + 1)))
            - (barycentricSubdivisionHomotopyLinearMap R (TopCat.of (Delta (m + 1))) m).hom
                ((singularBoundary R (TopCat.of (Delta (m + 1))) m).hom
                  (chainGenerator R (TopCat.of (Delta (m + 1))) (m + 1)
                    (stdSimplexIdSingularSimplex (m + 1))))) := by sorry

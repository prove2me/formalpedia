-- Prove2me | Theorems.hex_b1.hex_09.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivision_induces_identity_on_homology
-- name    : SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivision_induces_identity_on_homology
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:02:51.601202+00:00
-- url     : https://prove2.me/theorems/b109f352-93da-517c-bde9-ae1200a639a4
-- title:
--   Affine Barycentric Subdivision: barycentric Subdivision induces identity on homology
-- statement:
--   **Induced map on homology is the identity (named form).**
--
--   Since barycentric subdivision is chain-homotopic to the identity, it induces the
--   identity on every singular homology group.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionChainHomotopy.lean#L117-L122
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionChainHomotopy.lean#L117-L122

import Definitions.hex_50.hex_27.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainMap
import Definitions.hex_65.hex_e3.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyFormula
import Mathlib
import Definitions.hex_1d.hex_d0.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainHomotopy
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
set_option linter.deprecated false

theorem SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivision_induces_identity_on_homology
    (R : Type) [CommRing R] (X : TopCat.{0}) (n : ℕ) :
    HomologicalComplex.homologyMap (barycentricSubdivisionChainMap R X) n
      = 𝟙 ((singularChainComplex R X).homology n) := by sorry

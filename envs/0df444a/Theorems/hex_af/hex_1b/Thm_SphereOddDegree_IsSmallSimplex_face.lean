-- Prove2me | Theorems.hex_af.hex_1b.Thm_SphereOddDegree_IsSmallSimplex_face
-- name    : SphereOddDegree.IsSmallSimplex.face
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:31:57.121494+00:00
-- url     : https://prove2.me/theorems/af1bd46f-adfa-500f-962b-a3e5019c0d02
-- title:
--   Is Small Simplex: face
-- statement:
--   **Face stability.** Every boundary face of a small simplex is small: a face
--   has image contained in the image of the original simplex.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SmallSimplices.lean#L95-L98
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SmallSimplices.lean#L95-L98

import Definitions.hex_46.hex_1a.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricBoundaryCancellation
import Definitions.hex_b5.hex_c7.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallSimplices
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree

theorem SphereOddDegree.IsSmallSimplex.face {X : TopCat.{0}} {𝒰 : OpenCoverData X} {n : ℕ}
    {σ : singularSimplices X (n + 1)} (hσ : IsSmallSimplex 𝒰 σ) (i : Fin (n + 2)) :
    IsSmallSimplex 𝒰 (AlexanderWhitney.faceSimplex X n i σ) := by sorry

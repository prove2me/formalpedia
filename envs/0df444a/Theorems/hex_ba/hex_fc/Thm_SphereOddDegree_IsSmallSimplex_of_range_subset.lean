-- Prove2me | Theorems.hex_ba.hex_fc.Thm_SphereOddDegree_IsSmallSimplex_of_range_subset
-- name    : SphereOddDegree.IsSmallSimplex.of_range_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:40:17.865345+00:00
-- url     : https://prove2.me/theorems/bafce023-f136-5614-9b1b-f3229c357e87
-- title:
--   Is Small Simplex: of range subset
-- statement:
--   Smallness is inherited along any inclusion of ranges of the underlying
--   continuous maps.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SmallSimplices.lean#L71-L77
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SmallSimplices.lean#L71-L77

import Definitions.hex_46.hex_1a.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricBoundaryCancellation
import Definitions.hex_b5.hex_c7.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallSimplices
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree

theorem SphereOddDegree.IsSmallSimplex.of_range_subset {X : TopCat.{0}} {𝒰 : OpenCoverData X}
    {m n : ℕ} {σ : singularSimplices X n} {τ : singularSimplices X m}
    (hσ : IsSmallSimplex 𝒰 σ)
    (h : Set.range (mvSimplexMap τ) ⊆ Set.range (mvSimplexMap σ)) :
    IsSmallSimplex 𝒰 τ := by sorry

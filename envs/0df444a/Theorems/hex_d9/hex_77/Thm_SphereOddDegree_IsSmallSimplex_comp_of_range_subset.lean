-- Prove2me | Theorems.hex_d9.hex_77.Thm_SphereOddDegree_IsSmallSimplex_comp_of_range_subset
-- name    : SphereOddDegree.IsSmallSimplex.comp_of_range_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:26:58.981901+00:00
-- url     : https://prove2.me/theorems/d9777280-758e-5ec0-90e9-73201c27bc82
-- title:
--   Is Small Simplex: comp of range subset
-- statement:
--   If `τ` factors as `σ ∘ φ` for a continuous map `φ : Delta m → Delta n`
--   (at the level of underlying continuous maps), then smallness of `σ` implies
--   smallness of `τ`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SmallSimplices.lean#L82-L91
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SmallSimplices.lean#L82-L91

import Definitions.hex_46.hex_1a.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricBoundaryCancellation
import Definitions.hex_b5.hex_c7.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallSimplices
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree

theorem SphereOddDegree.IsSmallSimplex.comp_of_range_subset {X : TopCat.{0}} {𝒰 : OpenCoverData X}
    {m n : ℕ} {σ : singularSimplices X n} {τ : singularSimplices X m}
    (φ : C(Delta m, Delta n))
    (hcomp : mvSimplexMap τ = (mvSimplexMap σ).comp φ)
    (hσ : IsSmallSimplex 𝒰 σ) :
    IsSmallSimplex 𝒰 τ := by sorry

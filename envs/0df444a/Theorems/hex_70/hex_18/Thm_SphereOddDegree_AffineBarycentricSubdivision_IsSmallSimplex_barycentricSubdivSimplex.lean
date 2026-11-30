-- Prove2me | Theorems.hex_70.hex_18.Thm_SphereOddDegree_AffineBarycentricSubdivision_IsSmallSimplex_barycentricSubdivSimplex
-- name    : SphereOddDegree.AffineBarycentricSubdivision.IsSmallSimplex.barycentricSubdivSimplex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:16:51.043973+00:00
-- url     : https://prove2.me/theorems/7018c02d-befd-5f3b-9555-36a4b694f437
-- title:
--   Is Small Simplex: barycentric Subdiv Simplex
-- statement:
--   The Is Small Simplex construction uses the barycentric Subdiv Simplex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/IteratedSubdivisionSmallChains.lean#L21-L29
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/IteratedSubdivisionSmallChains.lean#L21-L29

import Definitions.hex_bc.hex_81.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallSimplex
import Mathlib
import Definitions.hex_f4.hex_dd.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallChains
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Limits
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
variable {X : TopCat.{0}}
set_option linter.deprecated false

theorem SphereOddDegree.AffineBarycentricSubdivision.IsSmallSimplex.barycentricSubdivSimplex {𝒰 : OpenCoverData X} {n : ℕ}
    {σ : singularSimplices X n} (hσ : IsSmallSimplex 𝒰 σ) (π : Equiv.Perm (Fin (n + 1))) :
    IsSmallSimplex 𝒰 (barycentricSubdivSimplex X n π σ) := by sorry

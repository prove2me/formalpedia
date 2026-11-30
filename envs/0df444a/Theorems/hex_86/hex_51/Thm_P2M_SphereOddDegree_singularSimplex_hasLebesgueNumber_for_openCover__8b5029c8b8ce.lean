-- Prove2me | Theorems.hex_86.hex_51.Thm_P2M_SphereOddDegree_singularSimplex_hasLebesgueNumber_for_openCover__8b5029c8b8ce
-- name    : P2M_SphereOddDegree_singularSimplex_hasLebesgueNumber_for_openCover__8b5029c8b8ce
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:17:22.524874+00:00
-- url     : https://prove2.me/theorems/865160cd-975a-5fd2-80bd-06ce1a02efc2
-- title:
--   P2 M Sphere Odd Degree singular Simplex has Lebesgue Number for open Cover  8b5029c8b8ce: P2 M Sphere Odd Degree singular Simplex has Lebesgue Number for open Cover  8b5029c8b8ce
-- statement:
--   Restatement of the Lebesgue-number theorem in terms of
--   `ExistsCoverMemberContainingImage`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularSimplexLebesgueNumber.lean#L77-L84
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularSimplexLebesgueNumber.lean#L77-L84

import Definitions.hex_b5.hex_c7.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallSimplices
import Mathlib
import Definitions.hex_71.hex_b9.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularSimplexLebesgueNumber
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree.AffineBarycentricSubdivision
open scoped Topology
open SphereOddDegree

theorem P2M_SphereOddDegree_singularSimplex_hasLebesgueNumber_for_openCover__8b5029c8b8ce
    {X : TopCat.{0}} (𝒰 : OpenCoverData X) {n : ℕ}
    (σ : singularSimplices X n) :
    ∃ eps : ℝ, 0 < eps ∧
      ∀ A : Set (Delta n), Metric.diam A < eps →
        ExistsCoverMemberContainingImage 𝒰 σ A := by sorry

alias «SphereOddDegree».«singularSimplex_hasLebesgueNumber_for_openCover'» := P2M_SphereOddDegree_singularSimplex_hasLebesgueNumber_for_openCover__8b5029c8b8ce

-- Prove2me | Theorems.hex_5d.hex_5e.Thm_SphereOddDegree_singularSimplex_hasLebesgueNumber_for_openCover
-- name    : SphereOddDegree.singularSimplex_hasLebesgueNumber_for_openCover
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:33:15.311156+00:00
-- url     : https://prove2.me/theorems/5d5e55c3-3529-5cdb-a86e-8c91c464d9f4
-- title:
--   Sphere Odd Degree: singular Simplex has Lebesgue Number for open Cover
-- statement:
--   The Sphere Odd Degree construction uses the singular Simplex has Lebesgue Number for open Cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularSimplexLebesgueNumber.lean#L47-L73
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularSimplexLebesgueNumber.lean#L47-L73

import Definitions.hex_b5.hex_c7.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallSimplices
import Mathlib
import Definitions.hex_71.hex_b9.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularSimplexLebesgueNumber
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree.AffineBarycentricSubdivision
open scoped Topology
open SphereOddDegree

theorem SphereOddDegree.singularSimplex_hasLebesgueNumber_for_openCover
    {X : TopCat.{0}} (𝒰 : OpenCoverData X) {n : ℕ}
    (σ : singularSimplices X n) :
    ∃ eps : ℝ, 0 < eps ∧
      ∀ A : Set (Delta n), Metric.diam A < eps →
        ∃ U ∈ 𝒰.sets, (mvSimplexMap σ) '' A ⊆ U := by sorry

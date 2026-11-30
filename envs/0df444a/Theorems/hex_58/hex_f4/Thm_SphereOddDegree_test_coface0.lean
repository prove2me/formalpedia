-- Prove2me | Theorems.hex_58.hex_f4.Thm_SphereOddDegree_test_coface0
-- name    : SphereOddDegree.test_coface0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:05:35.939818+00:00
-- url     : https://prove2.me/theorems/58f4f71d-b930-5ef7-bfec-9c3a8bece76f
-- title:
--   Sphere Odd Degree: test coface0
-- statement:
--   The Sphere Odd Degree construction uses the test coface0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularH0.lean#L25-L27
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularH0.lean#L25-L27

import Definitions.hex_7a.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_SubChainSubspaceBridge
import Definitions.hex_f8.hex_ea.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionCone
import Definitions.hex_59.hex_68.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularH0
set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
noncomputable section
open SphereOddDegree
variable {X : TopCat.{0}}

theorem SphereOddDegree.test_coface0 (x : Delta 0) : cofaceTop 0 0 x = ⟨Pi.single 1 1, single_mem_stdSimplex ℝ 1⟩ := by sorry

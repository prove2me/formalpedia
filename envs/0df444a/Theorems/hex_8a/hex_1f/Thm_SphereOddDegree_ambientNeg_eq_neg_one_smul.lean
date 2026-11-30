-- Prove2me | Theorems.hex_8a.hex_1f.Thm_SphereOddDegree_ambientNeg_eq_neg_one_smul
-- name    : SphereOddDegree.ambientNeg_eq_neg_one_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:39:09.903048+00:00
-- url     : https://prove2.me/theorems/8a1fd324-bc81-5335-9d8e-3c523acd4c82
-- title:
--   Sphere Odd Degree: ambient Neg eq neg one smul
-- statement:
--   The ambient antipodal map `x ↦ -x` on `ℝ^(n+1)`, as a linear endomorphism,
--   equals scalar multiplication by `-1`. This is the linear-algebra shadow of the
--   bundled `antipodal n` self-map (which is its restriction to the unit sphere).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/Degree.lean#L34-L38
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/Degree.lean#L34-L38

import Definitions.hex_cb.hex_9a.Def_NRR_OddSphereDegree_TopCatBridge
import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
import Definitions.hex_fe.hex_3a.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvariance
import Mathlib.LinearAlgebra.Determinant
import Definitions.hex_7e.hex_d2.Def_NRR_OddSphereDegree_AlgebraicTopology_Degree
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.ambientNeg_eq_neg_one_smul (n : ℕ) :
    (-LinearMap.id :
        EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
      = (-1 : ℝ) • LinearMap.id := by sorry

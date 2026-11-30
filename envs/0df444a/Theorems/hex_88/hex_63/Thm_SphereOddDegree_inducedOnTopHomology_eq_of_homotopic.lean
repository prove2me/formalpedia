-- Prove2me | Theorems.hex_88.hex_63.Thm_SphereOddDegree_inducedOnTopHomology_eq_of_homotopic
-- name    : SphereOddDegree.inducedOnTopHomology_eq_of_homotopic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:53:47.499186+00:00
-- url     : https://prove2.me/theorems/88634540-e5c0-5316-9365-19be913481d9
-- title:
--   Sphere Odd Degree: induced On Top Homology eq of homotopic
-- statement:
--   **Conditional homotopy invariance of the induced top-homology endomorphism.**
--
--   Assuming the prism operator, homotopic self-maps `f, g : C(Sphere n, Sphere n)`
--   induce the *same* endomorphism of `Hₙ(TopCat.sphere n; ℤ)`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/Degree.lean#L239-L243
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/Degree.lean#L239-L243

import Definitions.hex_cb.hex_9a.Def_NRR_OddSphereDegree_TopCatBridge
import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
import Definitions.hex_fe.hex_3a.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvariance
import Mathlib.LinearAlgebra.Determinant
import Definitions.hex_7e.hex_d2.Def_NRR_OddSphereDegree_AlgebraicTopology_Degree
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.inducedOnTopHomology_eq_of_homotopic
    (prism : SingularPrismOperator) {n : ℕ} {f g : C(Sphere n, Sphere n)}
    (h : ContinuousMap.Homotopic f g) :
    inducedOnTopHomology f = inducedOnTopHomology g := by sorry

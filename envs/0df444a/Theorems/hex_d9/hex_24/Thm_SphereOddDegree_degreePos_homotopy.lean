-- Prove2me | Theorems.hex_d9.hex_24.Thm_SphereOddDegree_degreePos_homotopy
-- name    : SphereOddDegree.degreePos_homotopy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:15:05.149481+00:00
-- url     : https://prove2.me/theorems/d924e574-6cce-5fb5-8214-af3b963bf969
-- title:
--   Sphere Odd Degree: degree Pos homotopy
-- statement:
--   **Homotopy invariance of the positive degree — unconditional.** Homotopic
--   self-maps of `Sphere n` (`n ≥ 1`) have equal degree. No prism hypothesis is
--   needed: `singularPrismOperator` is a theorem.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreePositiveIntegration.lean#L67-L70
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreePositiveIntegration.lean#L67-L70

import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
import Definitions.hex_a2.hex_20.Def_NRR_OddSphereDegree_AlgebraicTopology_DegreeHomotopyInvariance
import Definitions.hex_b3.hex_8d.Def_NRR_OddSphereDegree_DegreePositiveIntegration
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.degreePos_homotopy (o : SphereOrientationPos) {n : ℕ} (hn : 1 ≤ n)
    {f g : C(Sphere n, Sphere n)} (h : ContinuousMap.Homotopic f g) :
    degreePos o hn f = degreePos o hn g := by sorry

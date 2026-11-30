-- Prove2me | Theorems.hex_8b.hex_7e.Thm_SphereOddDegree_SphereOrientation_not_homotopic_of_degree_ne
-- name    : SphereOddDegree.SphereOrientation.not_homotopic_of_degree_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:50:23.225937+00:00
-- url     : https://prove2.me/theorems/8b7e7d8b-9c09-5feb-8d97-6bc452c894b1
-- title:
--   Sphere Orientation: not homotopic of degree ne
-- statement:
--   **Oriented homotopy-class invariant.** Self-maps of different oriented degree
--   are not homotopic (conditional on the prism operator).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeFunctorialityAndHomotopy.lean#L150-L153
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeFunctorialityAndHomotopy.lean#L150-L153

import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
import Definitions.hex_cc.hex_3f.Def_NRR_OddSphereDegree_DegreeFunctorialityAndHomotopy
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereOrientation
variable (o : SphereOrientation)

theorem SphereOddDegree.SphereOrientation.not_homotopic_of_degree_ne (prism : SingularPrismOperator) {n : ℕ}
    {f g : C(Sphere n, Sphere n)} (h : o.degree f ≠ o.degree g) :
    ¬ ContinuousMap.Homotopic f g := by sorry

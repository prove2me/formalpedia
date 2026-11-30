-- Prove2me | Theorems.hex_8e.hex_23.Thm_SphereOddDegree_projLiftPath_zero
-- name    : SphereOddDegree.projLiftPath_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:53:51.549593+00:00
-- url     : https://prove2.me/theorems/8e2326f0-abfa-5bad-9948-0ba552a54825
-- title:
--   Sphere Odd Degree: proj Lift Path zero
-- statement:
--   `projLiftPath` starts at the chosen fibre point `e`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Monodromy.lean#L165-L166
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Monodromy.lean#L165-L166

import Definitions.hex_18.hex_a7.Def_NRR_OddSphereDegree_Covering
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy
set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory unitInterval
variable (n : ℕ) (γ : C(unitInterval, RP n)) (e : Sphere n) (h : γ 0 = proj n e)

theorem SphereOddDegree.projLiftPath_zero : projLiftPath n γ e h 0 = e := by sorry

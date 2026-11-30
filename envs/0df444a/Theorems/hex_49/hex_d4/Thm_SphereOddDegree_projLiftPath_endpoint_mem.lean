-- Prove2me | Theorems.hex_49.hex_d4.Thm_SphereOddDegree_projLiftPath_endpoint_mem
-- name    : SphereOddDegree.projLiftPath_endpoint_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:55:41.026016+00:00
-- url     : https://prove2.me/theorems/49d465fa-e043-55ca-8351-270a9a290a78
-- title:
--   Sphere Odd Degree: proj Lift Path endpoint mem
-- statement:
--   The endpoint of the lifted path lies in the fibre over `γ 1`: its image
--   under `proj n` is exactly the endpoint of `γ`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Monodromy.lean#L170-L171
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Monodromy.lean#L170-L171

import Definitions.hex_18.hex_a7.Def_NRR_OddSphereDegree_Covering
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy
set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory unitInterval
variable (n : ℕ) (γ : C(unitInterval, RP n)) (e : Sphere n) (h : γ 0 = proj n e)

theorem SphereOddDegree.projLiftPath_endpoint_mem : proj n (projLiftPath n γ e h 1) = γ 1 := by sorry

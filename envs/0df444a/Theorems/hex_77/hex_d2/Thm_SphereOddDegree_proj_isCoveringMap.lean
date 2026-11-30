-- Prove2me | Theorems.hex_77.hex_d2.Thm_SphereOddDegree_proj_isCoveringMap
-- name    : SphereOddDegree.proj_isCoveringMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:31:14.04552+00:00
-- url     : https://prove2.me/theorems/77d2e914-dd6d-5f01-87ec-2411eb7715d3
-- title:
--   Sphere Odd Degree: proj is Covering Map
-- statement:
--   The projection `proj n : S^n → RP n` is a covering map: the canonical double
--   cover of real projective space by the sphere.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Covering.lean#L154-L158
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Covering.lean#L154-L158

import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Mathlib.Topology.Covering.Quotient
import Definitions.hex_18.hex_a7.Def_NRR_OddSphereDegree_Covering
set_option autoImplicit true
noncomputable section
open SphereOddDegree
attribute [local instance] SphereOddDegree.antipodalSMul
attribute [local instance] SphereOddDegree.antipodalMulAction
attribute [local instance] SphereOddDegree.antipodalContinuousConstSMul
attribute [local instance] SphereOddDegree.antipodalIsCancelSMul

theorem SphereOddDegree.proj_isCoveringMap (n : ℕ) :
    IsCoveringMap (proj n : Sphere n → RP n) := by sorry

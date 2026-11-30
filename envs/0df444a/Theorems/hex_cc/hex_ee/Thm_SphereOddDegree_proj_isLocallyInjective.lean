-- Prove2me | Theorems.hex_cc.hex_ee.Thm_SphereOddDegree_proj_isLocallyInjective
-- name    : SphereOddDegree.proj_isLocallyInjective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:53:23.504372+00:00
-- url     : https://prove2.me/theorems/ccee9399-f8f7-5cfc-8717-1cb14a5edfe3
-- title:
--   Sphere Odd Degree: proj is Locally Injective
-- statement:
--   `proj n` is locally injective: every point has a neighborhood on which the
--   projection is injective. A consequence of `proj n` being a local
--   homeomorphism.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Covering.lean#L180-L182
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Covering.lean#L180-L182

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

theorem SphereOddDegree.proj_isLocallyInjective (n : ℕ) :
    IsLocallyInjective (proj n : Sphere n → RP n) := by sorry

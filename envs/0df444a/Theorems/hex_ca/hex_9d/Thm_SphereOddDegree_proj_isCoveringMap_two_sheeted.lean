-- Prove2me | Theorems.hex_ca.hex_9d.Thm_SphereOddDegree_proj_isCoveringMap_two_sheeted
-- name    : SphereOddDegree.proj_isCoveringMap_two_sheeted
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:53:36.802536+00:00
-- url     : https://prove2.me/theorems/ca9d7047-7ade-5d88-b156-a3e60e104b75
-- title:
--   Sphere Odd Degree: proj is Covering Map two sheeted
-- statement:
--   The projection `proj n : S^n → RP n` is a two-sheeted covering map: it is a
--   covering map and every fiber has exactly two elements. This packages the
--   covering-map property with the fiber-cardinality fact
--   (`proj_fiber_encard_eq_two`) into the single statement "canonical double
--   cover".
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Covering.lean#L198-L201
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Covering.lean#L198-L201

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

theorem SphereOddDegree.proj_isCoveringMap_two_sheeted (n : ℕ) :
    IsCoveringMap (proj n : Sphere n → RP n) ∧
      ∀ q : RP n, (proj n ⁻¹' {q}).encard = 2 := by sorry

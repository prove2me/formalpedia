-- Prove2me | Theorems.hex_59.hex_65.Thm_Ehrhart_WeightedTorusDistributionBridge_integral_logarithmicCoordinates_eq_jacobian
-- name    : Ehrhart.WeightedTorusDistributionBridge.integral_logarithmicCoordinates_eq_jacobian
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:54:52.714743+00:00
-- url     : https://prove2.me/theorems/59655950-4e57-4a12-9eee-ce8eed6974ab
-- title:
--   Ehrhart.WeightedTorusDistributionBridge.integral_logarithmicCoordinates_eq_jacobian
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | EhrhartVolumeInequality | external Lean 4.33.1 validation; bundle SHA256 7150ea60aef8441515028279454832b05d0f964f3966505d147b2c1d8afe9763

import Mathlib
import Definitions.hex_cf.hex_c0.Def_EhrhartVolumeInequality
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] _p2m_local_instance_3610026555_5
noncomputable section
open Ehrhart
open Set MeasureTheory
open scoped BigOperators ENNReal
open Ehrhart.WeightedTorusDistributionBridge
open Set Function MeasureTheory Filter
open scoped BigOperators ENNReal InnerProductSpace Topology Convolution
attribute [local instance] Ehrhart.WeightedTorusDistributionBridge._p2m_local_instance_3610026555_18903
attribute [local instance] Ehrhart.WeightedTorusDistributionBridge._p2m_local_instance_3610026555_18906

theorem Ehrhart.WeightedTorusDistributionBridge.integral_logarithmicCoordinates_eq_jacobian {n : ℕ}
    (g : TorusCharacters.LogSpace n → ℂ) :
    (∫ p : Space n × Space n,
      g (JointHolomorphicLaurentFourierCompatibility.logarithmicPoint
        p.1 p.2)
      ∂(volume : Measure (Space n × Space n))) =
      logarithmicCoverJacobianFactor n •
        (∫ z : TorusCharacters.LogSpace n, g z
          ∂(volume : Measure (TorusCharacters.LogSpace n))) := by sorry

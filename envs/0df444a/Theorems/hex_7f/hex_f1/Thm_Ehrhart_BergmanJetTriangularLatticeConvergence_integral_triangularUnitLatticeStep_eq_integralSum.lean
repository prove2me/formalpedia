-- Prove2me | Theorems.hex_7f.hex_f1.Thm_Ehrhart_BergmanJetTriangularLatticeConvergence_integral_triangularUnitLatticeStep_eq_integralSum
-- name    : Ehrhart.BergmanJetTriangularLatticeConvergence.integral_triangularUnitLatticeStep_eq_integralSum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:14.348624+00:00
-- url     : https://prove2.me/theorems/7ff17871-4ccb-426a-9ab7-48903077be6c
-- title:
--   Ehrhart.BergmanJetTriangularLatticeConvergence.integral_triangularUnitLatticeStep_eq_integralSum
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
open Ehrhart.BergmanJetTriangularLatticeConvergence
open Set Filter MeasureTheory Metric
open LatticeAsymptotics
open scoped BigOperators ENNReal NNReal Topology

theorem Ehrhart.BergmanJetTriangularLatticeConvergence.integral_triangularUnitLatticeStep_eq_integralSum {n : ℕ}
    (B : BoxIntegral.Box (Fin n))
    (s : Set (Space n))
    (G : ℕ → Space n → ℝ)
    (k : ℕ) :
    (∫ x : Space n, triangularUnitLatticeStep B s G k x
      ∂(volume : Measure (Space n))) =
      BoxIntegral.integralSum (s.indicator (G (k + 1)))
        (BoxIntegral.BoxAdditiveMap.toSMul
          (Measure.toBoxAdditive (volume : Measure (Space n))))
        (BoxIntegral.unitPartition.prepartition (k + 1) B) := by sorry

-- Prove2me | Theorems.hex_a2.hex_0d.Thm_Ehrhart_WeightedTorusDolbeault_angularWeakDolbeaultResolvent_moment_components
-- name    : Ehrhart.WeightedTorusDolbeault.angularWeakDolbeaultResolvent_moment_components
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:54:57.23131+00:00
-- url     : https://prove2.me/theorems/a20d8bd5-65ba-4cce-b897-b5ac0d21ca13
-- title:
--   Ehrhart.WeightedTorusDolbeault.angularWeakDolbeaultResolvent_moment_components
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
open Ehrhart.WeightedTorusDolbeault
open Set Function MeasureTheory Filter Matrix
open WeightedTorusHilbert JetEnvelopeSlopeConvergence ComplexKillingSaturationBridge
open WeightedTorusDistributionBridge MatrixTorusBochnerIdentity
open scoped BigOperators ENNReal ComplexConjugate InnerProductSpace
  Topology ContDiff

theorem Ehrhart.WeightedTorusDolbeault.angularWeakDolbeaultResolvent_moment_components {n : ℕ}
    (a : LogTorus n → ℝ)
    (f : angularWeightedScalarL2 a)
    (v : angularDolbeaultGraph a) :
    @inner ℂ (angularWeightedScalarL2 a) _
      (WithLp.fst (angularWeakDolbeaultResolvent a f :
        angularDolbeaultGraphAmbient a))
      (WithLp.fst (v : angularDolbeaultGraphAmbient a)) +
    @inner ℂ (angularWeightedFormL2 a) _
      (WithLp.snd (angularWeakDolbeaultResolvent a f :
        angularDolbeaultGraphAmbient a))
      (WithLp.snd (v : angularDolbeaultGraphAmbient a)) =
    @inner ℂ (angularWeightedScalarL2 a) _ f
      (WithLp.fst (v : angularDolbeaultGraphAmbient a)) := by sorry

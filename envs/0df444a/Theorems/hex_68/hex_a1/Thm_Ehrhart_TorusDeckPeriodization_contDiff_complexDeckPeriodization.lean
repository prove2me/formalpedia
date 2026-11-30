-- Prove2me | Theorems.hex_68.hex_a1.Thm_Ehrhart_TorusDeckPeriodization_contDiff_complexDeckPeriodization
-- name    : Ehrhart.TorusDeckPeriodization.contDiff_complexDeckPeriodization
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:01.857667+00:00
-- url     : https://prove2.me/theorems/68a10825-e58b-47a9-9bd9-443334c67880
-- title:
--   Ehrhart.TorusDeckPeriodization.contDiff_complexDeckPeriodization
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
open Ehrhart.TorusDeckPeriodization
open Set Function Filter MeasureTheory Matrix
open scoped BigOperators ENNReal ComplexConjugate InnerProductSpace
  MatrixOrder Topology ContDiff Convolution

theorem Ehrhart.TorusDeckPeriodization.contDiff_complexDeckPeriodization
    {n : ℕ} {r : ℕ}
    {ψ : TorusCharacters.LogSpace n → ℂ}
    (hψ : ContDiff ℝ r ψ)
    (hψcompact : HasCompactSupport ψ) :
    ContDiff ℝ r (complexDeckPeriodization ψ) := by sorry

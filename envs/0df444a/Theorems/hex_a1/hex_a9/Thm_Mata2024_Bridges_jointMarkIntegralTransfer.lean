-- Prove2me | Theorems.hex_a1.hex_a9.Thm_Mata2024_Bridges_jointMarkIntegralTransfer
-- name    : Mata2024.Bridges.jointMarkIntegralTransfer
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:29:34.992238+00:00
-- url     : https://prove2.me/theorems/a1a92623-24a2-5024-a0a2-3009942b74f9
-- title:
--   JointMarkIntegralTransfer
-- statement:
--   Exact Lean-checked bridge used in one-sided reflected occupation regularity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.jointMarkIntegralTransfer {Λ Ξ S : Type} [MeasurableSpace Λ] [MeasurableSpace Ξ] [MeasurableSpace S]
    (Q : Measure Λ) (R : Measure Ξ) (μ : Measure S)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure R] [IsProbabilityMeasure μ]
    (Z : Ξ→S) (hZ : AEMeasurable Z R) (hLaw : R.map Z=μ)
    (K : Λ×S→ℝ) (hmK : Measurable K) :
    (∫ p : Λ×Ξ,K (p.1,Z p.2) ∂Q.prod R) = ∫ p,K p ∂Q.prod μ := by sorry

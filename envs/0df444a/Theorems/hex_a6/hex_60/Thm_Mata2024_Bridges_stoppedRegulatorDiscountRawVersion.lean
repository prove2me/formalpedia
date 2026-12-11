-- Prove2me | Theorems.hex_a6.hex_60.Thm_Mata2024_Bridges_stoppedRegulatorDiscountRawVersion
-- name    : Mata2024.Bridges.stoppedRegulatorDiscountRawVersion
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:47:52.161225+00:00
-- url     : https://prove2.me/theorems/a660ab8d-f647-5e2a-9448-2462fbec55c3
-- title:
--   Measurable raw stopped regulator cash
-- statement:
--   Measurable raw stopped regulator cash. The statement preserves the exact path and measurability assumptions of the clock reduction.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.stoppedRegulatorDiscountRawVersion {U : Type} [MeasurableSpace U] (g : ℝ≥0×U → ℝ) (hg : Measurable g)
    (q : ℝ) (hq : 0 < q) :
    ∃ G : U×ℝ → ℝ≥0∞, Measurable G ∧
      ∀ (u : U) (A : ℝ≥0 → ℝ), (∀ t, A t = g (t,u)) →
        Monotone A → 0 ≤ A 0 → (∀ t, ContinuousWithinAt A (Ici t) t) →
        ∀ a ≥ 0, G (u,a) = ∫⁻ s in Ico (0:ℝ) a, ENNReal.ofReal (Real.exp (-q*s)) ∂pathMeasure A := by sorry

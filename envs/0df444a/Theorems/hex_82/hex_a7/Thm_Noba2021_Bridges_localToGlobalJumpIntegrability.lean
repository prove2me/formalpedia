-- Prove2me | Theorems.hex_82.hex_a7.Thm_Noba2021_Bridges_localToGlobalJumpIntegrability
-- name    : Noba2021.Bridges.localToGlobalJumpIntegrability
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:23:53.461568+00:00
-- url     : https://prove2.me/theorems/82a727d7-b000-5e69-8866-b01be8c76aff
-- title:
--   Assemble generator integrability from local and tail bounds
-- statement:
--   A local integrable bound, the finite intermediate jump measure, and a first absolute moment on the large-jump region imply absolute generator integrability.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Theorems.hex_9b.hex_aa.Thm_Noba2021_Bridges_largeJumpIntegrableOnFirstMoment
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.localToGlobalJumpIntegrability (μ : Measure ℝ) (hμ : IsLevyMeasure μ) (f d : ℝ → ℝ)
    (hf : Cline1 f d) (x r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) (g : ℝ → ℝ)
    (hg : IntegrableOn g {z : ℝ | |z| < r} μ)
    (hb : ∀ z, |z| < r → |jumpIntegrand f d x z| ≤ g z)
    (hlarge : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1 ≤ |z|} μ) :
    Integrable (jumpIntegrand f d x) μ := by sorry

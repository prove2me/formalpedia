-- Prove2me | Theorems.hex_52.hex_9f.Thm_Mata2024_Bridges_rawHazardRegulatorCash
-- name    : Mata2024.Bridges.rawHazardRegulatorCash
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:48:54.775497+00:00
-- url     : https://prove2.me/theorems/529fc510-6308-525d-8688-b535edcac2b5
-- title:
--   Raw Hazard Regulator Cash
-- statement:
--   Raw Hazard Regulator Cash. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.rawHazardRegulatorCash {U : Type} [MeasurableSpace U] (k A : ℝ≥0×U → ℝ) (hk : Measurable k) (hmA : Measurable A)
    (a b : ℝ) (ha : 0 < a) (hK : ∀ z, a ≤ k z ∧ k z ≤ b) :
    let D (t : ℝ) (u : U) := Real.exp (-(∫ s in (0:ℝ)..(t.toNNReal:ℝ),k (s.toNNReal,u)))
    ∃ G : U → ℝ≥0∞, Measurable G ∧
      ∀ u : U, Monotone (fun t => A (t,u)) → 0 ≤ A (0,u) →
        (∀ t, ContinuousWithinAt (fun s => A (s,u)) (Ici t) t) →
        G u = ∫⁻ t, ENNReal.ofReal (D t u) ∂pathMeasure (fun s => A (s,u)) := by sorry

-- Prove2me | Theorems.hex_a3.hex_c5.Thm_Noba2021_Bridges_actualLevySmoothUniformStep
-- name    : Noba2021.Bridges.actualLevySmoothUniformStep
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:23:08.641774+00:00
-- url     : https://prove2.me/theorems/a3c5919b-0fae-5fb4-9213-152f3473f6c6
-- title:
--   Uniform actual Lévy generator convergence for smooth Lipschitz payoffs
-- statement:
--   Combine exact jump cutoffs, Taylor remainder bounds, and a uniform error envelope for the original two-sided process.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_89.hex_4d.Thm_Noba2021_Bridges_actualLevyCutoffExpansion
import Theorems.hex_fa.hex_8b.Thm_Noba2021_Bridges_smoothJumpPayoffIntegrable
import Theorems.hex_9a.hex_51.Thm_Noba2021_Bridges_taylorBoundsSmoothPayoff
import Theorems.hex_ec.hex_40.Thm_Noba2021_Bridges_uniformStepFromSmallCutoff
import Theorems.hex_b8.hex_05.Thm_Noba2021_Bridges_uniformUnitErrorEnvelope
import Theorems.hex_f4.hex_f2.Thm_Noba2021_Bridges_quadraticEnergyAtZeroCutoff
import Theorems.hex_00.hex_bc.Thm_Noba2021_Bridges_restrictedLevyMeasureCutoff
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.actualLevySmoothUniformStep {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (w : ℝ → ℝ) (L : ℝ≥0) (hw : LipschitzWith L w) (hD : ContDiff ℝ 3 w)
    (B₂ B₃ : ℝ) (h₂ : 0 ≤ B₂) (h₃ : 0 ≤ B₃)
    (hb₂ : ∀ x, |iteratedDeriv 2 w x|≤B₂)
    (hb₃ : ∀ x, |iteratedDeriv 3 w x|≤B₃) :
    ∃ e : ℝ → ℝ, (∀ t, 0 ≤ e t) ∧ Tendsto e (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      ∀ t : ℝ≥0, 0 < t → t ≤ 1 → ∀ x,
        |(∫ ω, w (x+M.X t ω) ∂P)-w x-
          (t:ℝ)*generator M w (deriv w) (iteratedDeriv 2 w) x| ≤ (t:ℝ)*e t := by sorry

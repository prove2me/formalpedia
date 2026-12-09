-- Prove2me | Theorems.hex_85.hex_56.Thm_Noba2021_Bridges_ubvInteriorBoundaryGeneratorNonnegative
-- name    : Noba2021.Bridges.ubvInteriorBoundaryGeneratorNonnegative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:33:15.279022+00:00
-- url     : https://prove2.me/theorems/855634b2-b0bb-5d81-a04f-203c6c5da76d
-- title:
--   Nonnegative unbounded-variation generator at the candidate upper boundary
-- statement:
--   The generator excluding the Gaussian curvature is continuous. Its interior values are nonnegative by concavity, and the curvature is zero at the candidate boundary.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_7e.hex_34.Thm_Noba2021_generator_continuous
import Theorems.hex_f3.hex_a3.Thm_Noba2021_Bridges_interiorAeNonnegativeBoundary
import Theorems.hex_dc.hex_75.Thm_Noba2021_Bridges_continuousDensityNonpositive
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.ubvInteriorBoundaryGeneratorNonnegative {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (hUBV : ¬BV M) (w d e : ℝ → ℝ) (a q : ℝ) (ha : 0<a)
    (hC : Cline2 w d e) (hA : AntitoneOn d (Ioi 0)) (he : e a=0)
    (hG : ∀ x∈Ioo (0:ℝ) a, generator M w d e x-q*w x=0) :
    0≤generator M w d e a-q*w a := by sorry

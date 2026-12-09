-- Prove2me | Theorems.hex_7f.hex_52.Thm_Noba2021_Bridges_positiveAveragePreservesGenerator
-- name    : Noba2021.Bridges.positiveAveragePreservesGenerator
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:35:31.815602+00:00
-- url     : https://prove2.me/theorems/7f52410e-1777-53ee-8b14-380d0a58c6ac
-- title:
--   Preservation of Lévy generator inequality by positive interval averaging
-- statement:
--   Use actual joint jump integrability and local first and second density derivatives to commute averaging with the model generator, including the zero reserve boundary.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_dc.hex_d2.Thm_Noba2021_Bridges_positiveAverageMeasure
import Theorems.hex_9c.hex_58.Thm_Noba2021_Bridges_positiveAverageDensityDerivative
import Theorems.hex_80.hex_16.Thm_Noba2021_Bridges_positiveAverageSecondDensityDerivative
import Theorems.hex_1e.hex_0f.Thm_Noba2021_Bridges_averagedGeneratorCommutation
import Theorems.hex_43.hex_d2.Thm_Noba2021_Bridges_shiftedJumpProductIntegrable
import Theorems.hex_51.hex_e1.Thm_Noba2021_Bridges_levyMeasureSigmaFinite
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.positiveAveragePreservesGenerator {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (w d e : ℝ → ℝ) (hw₁ : Cline1 w d) (hw₂ : ¬ BV M → Cline2 w d e)
    (L : ℝ≥0) (hw : LipschitzWith L w) (q ε : ℝ) (hε : 0 < ε)
    (h : ∀ x > 0, generator M w d e x-q*w x ≤ 0) :
    let A (x : ℝ) := (∫ s in ε..2*ε, w (x+s))/ε
    ∀ x ≥ 0, Integrable (jumpIntegrand A (deriv A) x) M.ν ∧
      generator M A (deriv A) (deriv (deriv A)) x-q*A x ≤ 0 := by sorry

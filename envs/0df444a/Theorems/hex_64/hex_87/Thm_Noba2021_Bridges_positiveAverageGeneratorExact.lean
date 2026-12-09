-- Prove2me | Theorems.hex_64.hex_87.Thm_Noba2021_Bridges_positiveAverageGeneratorExact
-- name    : Noba2021.Bridges.positiveAverageGeneratorExact
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:05:32.184121+00:00
-- url     : https://prove2.me/theorems/6487050b-55de-5f8f-b853-fd367e2f3d84
-- title:
--   Exact generator commutation for one-sided averaging
-- statement:
--   After local Taylor domination permits Fubini, the actual discounted Lévy generator commutes with positive reserve shifts on the entire nonnegative domain.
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

theorem Noba2021.Bridges.positiveAverageGeneratorExact {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (w d e : ℝ → ℝ) (hw₁ : Cline1 w d) (hw₂ : ¬ BV M → Cline2 w d e)
    (L : ℝ≥0) (hw : LipschitzWith L w) (q ε : ℝ) (hε : 0 < ε) :
    let A (x : ℝ) := (∫ s in ε..2*ε, w (x+s))/ε
    ∀ x ≥ 0, Integrable (jumpIntegrand A (deriv A) x) M.ν ∧
      generator M A (deriv A) (deriv (deriv A)) x-q*A x =
        (∫ s in ε..2*ε, generator M w d e (x+s)-q*w (x+s))/ε := by sorry

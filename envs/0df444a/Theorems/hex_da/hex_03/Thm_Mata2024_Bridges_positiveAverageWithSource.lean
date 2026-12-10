-- Prove2me | Theorems.hex_da.hex_03.Thm_Mata2024_Bridges_positiveAverageWithSource
-- name    : Mata2024.Bridges.positiveAverageWithSource
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T15:17:13.264878+00:00
-- url     : https://prove2.me/theorems/da032700-e5a5-5bfa-ab2a-40f586bcedef
-- title:
--   Positive averaging preserves the verification inequality with running reward
-- statement:
--   Averaging over positive shifts commutes with the Lévy generator. A nondecreasing running source is bounded below at every shifted point by its original value, preserving the inequality.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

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

theorem Mata2024.Bridges.positiveAverageWithSource {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (w d e : ℝ → ℝ) (hw₁ : Cline1 w d) (hw₂ : ¬ BV M → Cline2 w d e)
    (L : ℝ≥0) (hw : LipschitzWith L w) (q ε : ℝ) (hε : 0 < ε)
    (p : ℝ → ℝ) (hp : MonotoneOn p (Ici 0))
    (h : ∀ x > 0, generator M w d e x-q*w x+p x ≤ 0) :
    let A (x : ℝ) := (∫ s in ε..2*ε, w (x+s))/ε
    ∀ x ≥ 0, Integrable (jumpIntegrand A (deriv A) x) M.ν ∧
      generator M A (deriv A) (deriv (deriv A)) x-q*A x+p x ≤ 0 := by sorry

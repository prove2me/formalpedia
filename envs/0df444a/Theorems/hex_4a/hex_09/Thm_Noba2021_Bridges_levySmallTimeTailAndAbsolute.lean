-- Prove2me | Theorems.hex_4a.hex_09.Thm_Noba2021_Bridges_levySmallTimeTailAndAbsolute
-- name    : Noba2021.Bridges.levySmallTimeTailAndAbsolute
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:29:16.24122+00:00
-- url     : https://prove2.me/theorems/4a095f2b-79b4-5180-a71c-311ea338a5dc
-- title:
--   Actual small-time Lévy tail and absolute moment bounds
-- statement:
--   The mixed quadratic-linear moment controls the probability of a fixed-size jump over a small interval and gives a vanishing uniform absolute first moment.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_19.hex_c8.Thm_Noba2021_Bridges_levySmallTimeMixedMoment
import Theorems.hex_76.hex_da.Thm_Noba2021_Bridges_absoluteMomentFromMixedTruncation
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.levySmallTimeTailAndAbsolute {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      (∀ r > (0:ℝ), ∀ t : ℝ≥0, t≤1 →
        P {ω | r≤|M.X t ω|} ≤ (t:ℝ≥0∞)*(C/ENNReal.ofReal (min (r^2) r))) ∧
      (∀ t : ℝ≥0, 0<t → t≤1 → ∀ u≤t,
        (∫⁻ ω, ENNReal.ofReal |M.X u ω| ∂P) ≤
          ENNReal.ofReal (Real.sqrt (t:ℝ)+(1+(Real.sqrt (t:ℝ))⁻¹)*C.toReal*(t:ℝ))) := by sorry

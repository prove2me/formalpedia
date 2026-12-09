-- Prove2me | Theorems.hex_6e.hex_7e.Thm_Noba2021_Bridges_finitePositiveCoreIsUnboundedVariation
-- name    : Noba2021.Bridges.finitePositiveCoreIsUnboundedVariation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:35:04.27157+00:00
-- url     : https://prove2.me/theorems/6e7efb68-9a01-5f1a-892a-2e9f7b50f29a
-- title:
--   Finite positive jumps do not affect unbounded variation
-- statement:
--   The negative core retains the original unbounded variation and its Lévy measure has no nonnegative mass.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_80.hex_55.Def_LeanLevy_Levy_LevyKhintchine
import Theorems.hex_7f.hex_f3.Thm_Noba2021_Bridges_finitePositiveRestrictionPreservesVariation
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.finitePositiveCoreIsUnboundedVariation {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hBV : ¬ BV M) (hFin : M.ν (Ioi 0) < ⊤) (S : LevyKhintchineTriple)
    (hS : S.levyMeasure=M.ν.restrict (Iio (0:ℝ))) (hσ : S.gaussianVariance=M.σ2) :
    S.levyMeasure (Ici 0)=0 ∧
      ¬ (S.gaussianVariance=0 ∧
        ∫⁻ y in Ioo (-1 : ℝ) 0, ENNReal.ofReal |y| ∂S.levyMeasure < ⊤) := by sorry

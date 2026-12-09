-- Prove2me | Theorems.hex_9d.hex_6e.Thm_Noba2021_Bridges_classicalCoreDiscountedExitPayoffs
-- name    : Noba2021.Bridges.classicalCoreDiscountedExitPayoffs
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T21:14:13.117853+00:00
-- url     : https://prove2.me/theorems/9d6ed5a8-8931-56c2-9faa-2a7ce5714343
-- title:
--   Classical core two-sided exit payoffs agree with the real Noba payoffs
-- statement:
--   Transfer the existing Chapter 8 style expectation to the exact Noba strict-passage clocks and remove the nonnegative coercion.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_80.hex_55.Def_LeanLevy_Levy_LevyKhintchine
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_29.hex_5d.Def_Kyprianou_Ch06_MarkedPoissonPointProcess
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Set Filter Noba2021 AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.classicalCoreDiscountedExitPayoffs {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P F)
    (q a x : ℝ) (hq : 0<q) (hx : x∈Ioo 0 a) :
    let U := firstAbove (fun t w => x+L.X t w) a
    let D := firstBelow (fun t w => x+L.X t w) 0
    (∫ ω, if U ω<D ω then disc q (U ω) else 0 ∂P) =
        (twoSidedExitExpectationCorrected L q a x).toReal ∧
    (∫ ω, if D ω<U ω then disc q (D ω) else 0 ∂P) =
        (Noba2018.Periodic.downExitValue L q a x).toReal := by sorry

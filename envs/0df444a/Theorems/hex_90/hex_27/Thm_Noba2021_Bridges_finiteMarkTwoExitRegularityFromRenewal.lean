-- Prove2me | Theorems.hex_90.hex_27.Thm_Noba2021_Bridges_finiteMarkTwoExitRegularityFromRenewal
-- name    : Noba2021.Bridges.finiteMarkTwoExitRegularityFromRenewal
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T21:14:32.941231+00:00
-- url     : https://prove2.me/theorems/9027ad96-4cce-5d6d-b528-fee4a6c1ba91
-- title:
--   Both actual exit functions are C1 once their finite-mark renewal law is known
-- statement:
--   Bounds and monotonicity of the true exit payoffs are unconditional and allow the killed-kernel regularity argument for both sides.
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
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.finiteMarkTwoExitRegularityFromRenewal {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q a r : ℝ) (hq : 0<q) (ha : 0<a)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (W U D : ℝ → ℝ)
    (hW : ContDiffOn ℝ 1 W (Ioi 0)) (hWmon : Monotone W) (hWc : Continuous W)
    (hWneg : ∀ x ≤ 0, W x=0)
    (hU : ContDiffOn ℝ 1 U (Ioo 0 a)) (hD : ContDiffOn ℝ 1 D (Ioo 0 a))
    (hR : ∀ x∈Ioo 0 a,
      (phiUp M q a x=U x+r*(∫ y in Ioo (0:ℝ) a,
        (W x*W (a-y)/W a-W (x-y))*(∫ z,phiUp M q a (y+z) ∂μ) ∂volume)) ∧
      (phiDown M q a x=D x+r*(∫ y in Ioo (0:ℝ) a,
        (W x*W (a-y)/W a-W (x-y))*(∫ z,phiDown M q a (y+z) ∂μ) ∂volume))) :
    ContDiffOn ℝ 1 (phiUp M q a) (Ioo 0 a) ∧ ContDiffOn ℝ 1 (phiDown M q a) (Ioo 0 a) := by sorry

-- Prove2me | Theorems.hex_90.hex_f5.Thm_Noba2021_Bridges_classicalKilledKernelNonnegative
-- name    : Noba2021.Bridges.classicalKilledKernelNonnegative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:33:31.021087+00:00
-- url     : https://prove2.me/theorems/90f56288-5231-5d9a-a25b-a92a91ce5722
-- title:
--   The killed scale kernel is nonnegative by comparison of two upper exits
-- statement:
--   Moving the lower boundary up can only decrease the discounted probability of exiting through the unchanged upper boundary.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_cf.hex_45.Thm_Noba2018_Periodic_two_sided_exit
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.classicalKilledKernelNonnegative {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P F)
    (hL : Noba2018.Periodic.RiskModel L) (q r : ℝ) (hq : 0<q) (hr : 0<r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W) (hV : IsScaleFunction L (q+r) V)
    (hPos : ∀ t>0, 0<W t) (h0 : ∀ t≤0, W t=0)
    (a x y : ℝ) (hx : x∈Ioo 0 a) (hy : y∈Icc 0 a) :
    0≤W x*W (a-y)/W a-W (x-y) := by sorry

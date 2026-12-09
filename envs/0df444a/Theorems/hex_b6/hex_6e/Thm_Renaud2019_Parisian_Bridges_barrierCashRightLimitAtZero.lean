-- Prove2me | Theorems.hex_b6.hex_6e.Thm_Renaud2019_Parisian_Bridges_barrierCashRightLimitAtZero
-- name    : Renaud2019.Parisian.Bridges.barrierCashRightLimitAtZero
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:18:19.31464+00:00
-- url     : https://prove2.me/theorems/b66e2674-ed70-59ac-9c53-7c4ce5b48306
-- title:
--   Diagonal barrier cash converges down to zero barrier
-- statement:
--   Use the same Stieltjes measure for every diagonal start and continuity from above of the integrated discount within a finite dominating cash value.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_32.hex_61.Thm_Renaud2019_Parisian_Bridges_negativeOccupationHeightLimit
import Theorems.hex_72.hex_43.Thm_Renaud2019_Parisian_Bridges_occupationCashMeasurable
import Theorems.hex_76.hex_6b.Thm_AvramDividend_Classical_dividendMeasure_global_sfinite_kernel_exists
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- The diagonal barrier cash is right-continuous at zero along a decreasing
sequence if its first value is finite. All diagonal strategies have the same
cash measure; only the sign of the reserve changes with the barrier. -/

theorem Renaud2019.Parisian.Bridges.barrierCashRightLimitAtZero {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (p q : ℝ) (hp : 0 ≤ p)
    (b : ℕ → ℝ) (hbm : Antitone b) (hb : ∀ n, 0 ≤ b n)
    (hb0 : Tendsto b atTop (𝓝 0))
    (hPol : ∀ c ≥ 0, IsParisianPolicy L c (barrierStrategy L c c))
    (hfin : occupationPolicyValue L p q (b 0) (barrierStrategy L (b 0) (b 0)) ≠ ⊤) :
    Tendsto (fun n => occupationPolicyValue L p q (b n) (barrierStrategy L (b n) (b n))) atTop
      (𝓝 (occupationPolicyValue L p q 0 (barrierStrategy L 0 0))) := by sorry

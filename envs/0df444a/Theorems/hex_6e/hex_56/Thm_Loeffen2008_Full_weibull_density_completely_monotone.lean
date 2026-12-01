-- Prove2me | Theorems.hex_6e.hex_56.Thm_Loeffen2008_Full_weibull_density_completely_monotone
-- name    : Loeffen2008.Full.weibull_density_completely_monotone
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T19:07:28.420534+00:00
-- url     : https://prove2.me/theorems/6e563dd6-17c9-5b00-9a71-ae2e6c5bdf13
-- title:
--   Weibull Lévy density is completely monotone
-- statement:
--   For c>0 and 0<r<1, the Weibull density c*r*x^(r-1)*exp(-c*x^r) is smooth and completely monotone on the positive half-line.
-- source:
--   Loeffen (2008), Section 5; density family statement.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem Loeffen2008.Full.weibull_density_completely_monotone
    (c r : ℝ) (hc : 0 < c) (hr : 0 < r) (hr1 : r < 1) :
    ContDiffOn ℝ ⊤
      (fun x : ℝ => c*r*Real.rpow x (r-1)*Real.exp (-c*Real.rpow x r)) (Ioi 0) ∧
    ∀ (n : ℕ) (x : ℝ), 0 < x →
      0 ≤ (-1 : ℝ)^n * iteratedDerivWithin n
        (fun x : ℝ => c*r*Real.rpow x (r-1)*Real.exp (-c*Real.rpow x r)) (Ioi 0) x := by sorry

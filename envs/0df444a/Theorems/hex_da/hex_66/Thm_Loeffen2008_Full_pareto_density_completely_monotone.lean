-- Prove2me | Theorems.hex_da.hex_66.Thm_Loeffen2008_Full_pareto_density_completely_monotone
-- name    : Loeffen2008.Full.pareto_density_completely_monotone
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T19:07:28.124254+00:00
-- url     : https://prove2.me/theorems/da663811-f448-53bc-a6fa-7bcf09f46937
-- title:
--   Pareto Lévy density is completely monotone
-- statement:
--   For alpha>0, the Pareto density alpha*(1+x)^(-alpha-1) is smooth and completely monotone on the positive half-line.
-- source:
--   Loeffen (2008), Section 5; density family statement.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem Loeffen2008.Full.pareto_density_completely_monotone
    (α : ℝ) (hα : 0 < α) :
    ContDiffOn ℝ ⊤
      (fun x : ℝ => α*Real.rpow (1+x) (-α-1)) (Ioi 0) ∧
    ∀ (n : ℕ) (x : ℝ), 0 < x →
      0 ≤ (-1 : ℝ)^n * iteratedDerivWithin n
        (fun x : ℝ => α*Real.rpow (1+x) (-α-1)) (Ioi 0) x := by sorry

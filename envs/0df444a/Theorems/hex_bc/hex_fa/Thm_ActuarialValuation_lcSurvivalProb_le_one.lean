-- Prove2me | Theorems.hex_bc.hex_fa.Thm_ActuarialValuation_lcSurvivalProb_le_one
-- name    : ActuarialValuation.lcSurvivalProb_le_one
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T09:50:40.933388+00:00
-- url     : https://prove2.me/theorems/bcfaa80d-92e6-4160-b5c7-c7bc4d8909c5
-- title:
--   Mortality rate ratios and force-to-probability conversion: lcSurvivalProb_le_one
-- statement:
--   A nonnegative force of mortality gives at most unit one-year survival. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   m\ge0\Rightarrow p\le1
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 659. Ronald D. Lee and Lawrence R. Carter, Modeling and Forecasting U.S. Mortality, Journal of the American Statistical Association 87 (1992), pp. 659–671, https://doi.org/10.1080/01621459.1992.10475265; U.S. Social Security Administration, Out-of-Sample Performance of Stochastic Methods in Forecasting Age-Specific Mortality Rates (2008), https://www.ssa.gov/policy/docs/workingpapers/wp111.html. Parent topic: Age-period Lee-Carter mortality surface, log-linear mortality rate ratios, finite deterministic projection and cohort survival valuation. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://doi.org/10.1080/01621459.1992.10475265

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Definitions.hex_9b.hex_25.Def_actuarial_lcSurvivalProb

namespace ActuarialValuation

theorem lcSurvivalProb_le_one (force : ℝ) (h : 0 ≤ force) : lcSurvivalProb force ≤ 1 := by sorry

end ActuarialValuation

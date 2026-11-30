-- Prove2me | Theorems.hex_95.hex_ef.Thm_ActuarialValuation_lcRate_zero_period
-- name    : ActuarialValuation.lcRate_zero_period
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T09:40:06.126902+00:00
-- url     : https://prove2.me/theorems/95ef84aa-c0c7-48a9-8285-e47df06bdf6e
-- title:
--   Age-period Lee-Carter log mortality and drift: lcRate_zero_period
-- statement:
--   Zero index gives the exponential age baseline. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   m_{x,t}=e^{a_x}\text{ if }\kappa_t=0
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 659. Ronald D. Lee and Lawrence R. Carter, Modeling and Forecasting U.S. Mortality, Journal of the American Statistical Association 87 (1992), pp. 659–671, https://doi.org/10.1080/01621459.1992.10475265; U.S. Social Security Administration, Out-of-Sample Performance of Stochastic Methods in Forecasting Age-Specific Mortality Rates (2008), https://www.ssa.gov/policy/docs/workingpapers/wp111.html. Parent topic: Age-period Lee-Carter mortality surface, log-linear mortality rate ratios, finite deterministic projection and cohort survival valuation. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://doi.org/10.1080/01621459.1992.10475265

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Definitions.hex_08.hex_3d.Def_actuarial_lcRate

namespace ActuarialValuation

theorem lcRate_zero_period (a b : ℝ) : lcRate a b 0 = Real.exp a := by sorry

end ActuarialValuation

-- Prove2me | Theorems.hex_91.hex_e8.Thm_ActuarialValuation_crRatingExpectedPay_constant
-- name    : ActuarialValuation.crRatingExpectedPay_constant
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T19:11:47.546533+00:00
-- url     : https://prove2.me/theorems/91e87cc1-28df-4d3c-9450-3a61633c5be7
-- title:
--   Three-state rating migration and recoverable default claims: crRatingExpectedPay_constant
-- statement:
--   Certainty-valued credit payoffs do not depend on rating. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   \sum_j P_{ij}=1,\quad P_{\text{default,default}}=1
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 451. Robert C. Merton (1974), On the Pricing of Corporate Debt, Journal of Finance 29(2), 449–470, https://doi.org/10.1111/j.1540-6261.1974.tb03058.x; Jarrow, Lando and Turnbull (1997), Markov Model for the Term Structure of Credit Risk Spreads, https://doi.org/10.1093/rfs/10.2.481. Parent topic: Merton-style terminal firm assets, debt/equity limited liability, credit spread and absorbing finite-state rating transition and default-recovery bond cashflows. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://doi.org/10.1111/j.1540-6261.1974.tb03058.x

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Definitions.hex_40.hex_7f.Def_actuarial_crRatingExpectedPay

namespace ActuarialValuation

theorem crRatingExpectedPay_constant (P : Fin 3 → Fin 3 → ℝ) (i : Fin 3) (c : ℝ) (h : (∑ j : Fin 3, P i j)=1) : crRatingExpectedPay P i (fun _ => c)=c := by sorry

end ActuarialValuation

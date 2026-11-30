-- Prove2me | Theorems.hex_9c.hex_90.Thm_ActuarialValuation_crRatingTwoStep_stochastic
-- name    : ActuarialValuation.crRatingTwoStep_stochastic
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T19:11:02.938461+00:00
-- url     : https://prove2.me/theorems/9c9007df-07c3-4f77-bde7-b1c7125aeaf8
-- title:
--   Three-state rating migration and recoverable default claims: crRatingTwoStep_stochastic
-- statement:
--   A stochastic rating transition matrix remains stochastic after squaring. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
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
import Definitions.hex_d9.hex_3d.Def_actuarial_crRatingTwoStep

namespace ActuarialValuation

theorem crRatingTwoStep_stochastic (P : Fin 3 → Fin 3 → ℝ) (i : Fin 3) (h : ∀ j, (∑ k : Fin 3, P j k)=1) : (∑ k : Fin 3, crRatingTwoStep P i k)=1 := by sorry

end ActuarialValuation

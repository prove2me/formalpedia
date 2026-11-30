-- Prove2me | Theorems.hex_5c.hex_85.Thm_ActuarialValuation_crDebtPayoff_default
-- name    : ActuarialValuation.crDebtPayoff_default
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T19:03:58.042873+00:00
-- url     : https://prove2.me/theorems/5c852551-b49b-414f-a3ca-3d0d72c8355d
-- title:
--   Merton limited liability and terminal default payoffs: crDebtPayoff_default
-- statement:
--   In default creditors receive only the remaining company assets. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   E_T=(V_T-D)^+,\quad B_T=\min(V_T,D)
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 451. Robert C. Merton (1974), On the Pricing of Corporate Debt, Journal of Finance 29(2), 449–470, https://doi.org/10.1111/j.1540-6261.1974.tb03058.x; Jarrow, Lando and Turnbull (1997), Markov Model for the Term Structure of Credit Risk Spreads, https://doi.org/10.1093/rfs/10.2.481. Parent topic: Merton-style terminal firm assets, debt/equity limited liability, credit spread and absorbing finite-state rating transition and default-recovery bond cashflows. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://doi.org/10.1111/j.1540-6261.1974.tb03058.x

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Definitions.hex_fa.hex_b6.Def_actuarial_crDebtPayoff

namespace ActuarialValuation

theorem crDebtPayoff_default (assets debt : ℝ) (h : assets≤debt) : crDebtPayoff assets debt=assets := by sorry

end ActuarialValuation

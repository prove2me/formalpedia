-- Prove2me | Theorems.hex_89.hex_e2.Thm_ActuarialValuation_crExpectedAssets_split
-- name    : ActuarialValuation.crExpectedAssets_split
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T19:07:15.631159+00:00
-- url     : https://prove2.me/theorems/89e2fded-2baf-406d-b2f3-60b68ca4548a
-- title:
--   Finite default risk premiums and risk-neutral debt pricing: crExpectedAssets_split
-- statement:
--   Expected debt and equity payoffs exhaust expected firm value under structural priority. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   B_0=e^{-rT}\mathbb E^{\mathbb Q}[\min(V_T,D)]
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 451. Robert C. Merton (1974), On the Pricing of Corporate Debt, Journal of Finance 29(2), 449–470, https://doi.org/10.1111/j.1540-6261.1974.tb03058.x; Jarrow, Lando and Turnbull (1997), Markov Model for the Term Structure of Credit Risk Spreads, https://doi.org/10.1093/rfs/10.2.481. Parent topic: Merton-style terminal firm assets, debt/equity limited liability, credit spread and absorbing finite-state rating transition and default-recovery bond cashflows. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://doi.org/10.1111/j.1540-6261.1974.tb03058.x

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Definitions.hex_55.hex_21.Def_actuarial_crExpectedDebt
import Definitions.hex_d5.hex_5f.Def_actuarial_crExpectedEquity

namespace ActuarialValuation

theorem crExpectedAssets_split {m : ℕ} (p : Fin m → ℝ) (assets : Fin m → ℝ) (debt : ℝ) (ha : ∀ i, 0≤assets i) (hd : 0≤debt) : crExpectedDebt p assets debt+crExpectedEquity p assets debt=∑ i : Fin m, p i*assets i := by sorry

end ActuarialValuation

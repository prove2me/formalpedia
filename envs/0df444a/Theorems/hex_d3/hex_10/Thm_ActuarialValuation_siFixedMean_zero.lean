-- Prove2me | Theorems.hex_d3.hex_10.Thm_ActuarialValuation_siFixedMean_zero
-- name    : ActuarialValuation.siFixedMean_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T19:05:23.39233+00:00
-- url     : https://prove2.me/theorems/d31009bc-b591-4008-b87e-298bf33679b8
-- title:
--   Finite-scenario investment returns and fixed random rates: siFixedMean_zero
-- statement:
--   A finite discrete fixed-rate model begins at a sure one. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   S_n=(1+I)^n,\quad \mathbb{E}[S_n]=\sum_{\omega}p_{\omega}(1+I_{\omega})^n
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 13. S. David Promislow, Fundamentals of Actuarial Mathematics (2015), Chapters on stochastic rates and annuity accumulation; Shreve (2004), Stochastic Calculus for Finance I, Chapter 1, https://link.springer.com/book/10.1007/978-0-387-22527-2. Parent topic: Finite-scenario expectation and variance; fixed random rate versus independent annual rates, product sample space and fund contribution moments. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://link.springer.com/book/10.1007/978-0-387-22527-2

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Definitions.hex_9d.hex_50.Def_actuarial_siFixedMean

namespace ActuarialValuation

theorem siFixedMean_zero {m : ℕ} (p : Fin m → ℝ) (r : Fin m → ℝ) (h : (∑ j : Fin m, p j)=1) : siFixedMean p r 0=1 := by sorry

end ActuarialValuation

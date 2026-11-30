-- Prove2me | Theorems.hex_b2.hex_9e.Thm_ActuarialValuation_siMean_zero
-- name    : ActuarialValuation.siMean_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T19:03:35.377394+00:00
-- url     : https://prove2.me/theorems/b29e8c03-2783-4947-aac8-8d5cdb2d7f6e
-- title:
--   Finite-scenario investment returns and fixed random rates: siMean_zero
-- statement:
--   The zero scenario outcome has zero expectation. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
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
import Definitions.hex_97.hex_0f.Def_actuarial_siMean

namespace ActuarialValuation

theorem siMean_zero {m : ℕ} (p : Fin m → ℝ) : siMean p (fun _ => 0)=0 := by sorry

end ActuarialValuation

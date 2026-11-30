-- Prove2me | Theorems.hex_d5.hex_3b.Thm_ActuarialValuation_gmRelativity_positive
-- name    : ActuarialValuation.gmRelativity_positive
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T18:11:03.16399+00:00
-- url     : https://prove2.me/theorems/d53bc54a-220c-4e5b-a42a-e9284767ed7d
-- title:
--   Claims deviance, premium relativity and model comparison: gmRelativity_positive
-- statement:
--   Log-rate class relativities remain positive. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   D_{\text{Poi}}=2\left[y\log\left(\frac{y}{\mu}\right)-(y-\mu)\right]
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 373. J. A. Nelder and R. W. M. Wedderburn (1972), Generalized Linear Models, JRSS A 135:370–384, https://doi.org/10.2307/2344614; actuarial practice in casualty generalized linear models https://www.casact.org/sites/default/files/2021-03/05-Goldburd-Khare-Tevet.pdf. Parent topic: Positive insurance exposure offsets, Poisson log-link likelihood and score, Fisher information, deviance and multiplicative premium relativities. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://doi.org/10.2307/2344614

import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_2e.hex_0c.Def_actuarial_gmRelativity

namespace ActuarialValuation

theorem gmRelativity_positive (a b : ℝ) : 0<gmRelativity a b := by sorry

end ActuarialValuation

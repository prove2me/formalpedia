-- Prove2me | Theorems.hex_85.hex_41.Thm_ActuarialValuation_gmScore_zero_expected
-- name    : ActuarialValuation.gmScore_zero_expected
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T18:05:48.767233+00:00
-- url     : https://prove2.me/theorems/8541aa85-4b7a-4d0d-90b6-b6d84ed1a0bc
-- title:
--   Poisson log-likelihood, score and information: gmScore_zero_expected
-- statement:
--   A fitted mean equal to observed claims has zero canonical score. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   \ell(\eta)=y\log(Ee^\eta)-Ee^\eta,\quad U(\eta)=y-Ee^\eta
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 373. J. A. Nelder and R. W. M. Wedderburn (1972), Generalized Linear Models, JRSS A 135:370–384, https://doi.org/10.2307/2344614; actuarial practice in casualty generalized linear models https://www.casact.org/sites/default/files/2021-03/05-Goldburd-Khare-Tevet.pdf. Parent topic: Positive insurance exposure offsets, Poisson log-link likelihood and score, Fisher information, deviance and multiplicative premium relativities. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://doi.org/10.2307/2344614

import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_e0.hex_47.Def_actuarial_gmMean
import Definitions.hex_61.hex_d3.Def_actuarial_gmScore

namespace ActuarialValuation

theorem gmScore_zero_expected (claims exposure eta : ℝ) (h : claims=gmMean exposure eta) : gmScore claims exposure eta=0 := by sorry

end ActuarialValuation

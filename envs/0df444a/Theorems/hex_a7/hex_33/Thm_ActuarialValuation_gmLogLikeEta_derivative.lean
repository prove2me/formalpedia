-- Prove2me | Theorems.hex_a7.hex_33.Thm_ActuarialValuation_gmLogLikeEta_derivative
-- name    : ActuarialValuation.gmLogLikeEta_derivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T18:07:48.914699+00:00
-- url     : https://prove2.me/theorems/a7335760-df4e-4977-a8f4-2368104fab2e
-- title:
--   Poisson log-likelihood, score and information: gmLogLikeEta_derivative
-- statement:
--   The score is the actual derivative of the positive-exposure Poisson likelihood. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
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
import Definitions.hex_82.hex_63.Def_actuarial_gmLogLikeEta
import Definitions.hex_61.hex_d3.Def_actuarial_gmScore

namespace ActuarialValuation

theorem gmLogLikeEta_derivative (claims exposure eta : ℝ) (hE : 0<exposure) : HasDerivAt (fun x => gmLogLikeEta claims exposure x) (gmScore claims exposure eta) eta := by sorry

end ActuarialValuation

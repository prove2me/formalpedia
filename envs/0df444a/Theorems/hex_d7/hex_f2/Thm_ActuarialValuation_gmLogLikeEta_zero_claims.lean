-- Prove2me | Theorems.hex_d7.hex_f2.Thm_ActuarialValuation_gmLogLikeEta_zero_claims
-- name    : ActuarialValuation.gmLogLikeEta_zero_claims
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T18:05:19.002985+00:00
-- url     : https://prove2.me/theorems/d7f21f23-1da7-4203-98c1-921cc682b21e
-- title:
--   Poisson log-likelihood, score and information: gmLogLikeEta_zero_claims
-- statement:
--   The zero-claim likelihood penalises expected counts. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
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
import Definitions.hex_82.hex_63.Def_actuarial_gmLogLikeEta

namespace ActuarialValuation

theorem gmLogLikeEta_zero_claims (exposure eta : ℝ) : gmLogLikeEta 0 exposure eta= -gmMean exposure eta := by sorry

end ActuarialValuation

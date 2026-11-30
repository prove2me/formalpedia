-- Prove2me | Theorems.hex_a7.hex_1c.Thm_ActuarialValuation_gmRatingPremium_nonneg
-- name    : ActuarialValuation.gmRatingPremium_nonneg
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T18:12:25.000608+00:00
-- url     : https://prove2.me/theorems/a71c1992-850c-4563-ae39-21634bc2fb9d
-- title:
--   Claims deviance, premium relativity and model comparison: gmRatingPremium_nonneg
-- statement:
--   Positive exposure and severity give a nonnegative expected aggregate premium. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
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
import Definitions.hex_b6.hex_8e.Def_actuarial_gmRatingPremium

namespace ActuarialValuation

theorem gmRatingPremium_nonneg (exposure eta severity : ℝ) (he : 0≤exposure) (hs : 0≤severity) : 0≤gmRatingPremium exposure eta severity := by sorry

end ActuarialValuation

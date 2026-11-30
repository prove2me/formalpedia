-- Prove2me | Theorems.hex_ac.hex_c0.Thm_ActuarialValuation_gmMean_pos
-- name    : ActuarialValuation.gmMean_pos
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T18:01:58.242579+00:00
-- url     : https://prove2.me/theorems/acc0cc1b-372c-479d-bf46-a734939006e9
-- title:
--   Positive claim rates, log links and exposure offsets: gmMean_pos
-- statement:
--   Positive exposure and a log-link yield strictly positive claim counts. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   \mu=E e^\eta,\quad \log \mu=\log E+\eta
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 373. J. A. Nelder and R. W. M. Wedderburn (1972), Generalized Linear Models, JRSS A 135:370–384, https://doi.org/10.2307/2344614; actuarial practice in casualty generalized linear models https://www.casact.org/sites/default/files/2021-03/05-Goldburd-Khare-Tevet.pdf. Parent topic: Positive insurance exposure offsets, Poisson log-link likelihood and score, Fisher information, deviance and multiplicative premium relativities. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://doi.org/10.2307/2344614

import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_e0.hex_47.Def_actuarial_gmMean

namespace ActuarialValuation

theorem gmMean_pos (exposure eta : ℝ) (hE : 0<exposure) : 0<gmMean exposure eta := by sorry

end ActuarialValuation

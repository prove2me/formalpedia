-- Prove2me | Theorems.hex_98.hex_27.Thm_ActuarialValuation_cxSurvival_le_one
-- name    : ActuarialValuation.cxSurvival_le_one
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T18:06:51.847505+00:00
-- url     : https://prove2.me/theorems/98272073-bb9b-4ef4-b3ae-d30c5a682c44
-- title:
--   Positive proportional hazards and cumulative survival: cxSurvival_le_one
-- statement:
--   Nonnegative cumulative hazard bounds survival by one. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   \lambda(t\mid z)=\lambda_0(t)e^{\beta z},\quad S(t\mid z)=e^{-\Lambda_0(t)e^{\beta z}}
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 190. D. R. Cox (1972), Regression Models and Life-Tables, Journal of the Royal Statistical Society B 34:187–202, https://doi.org/10.1111/j.2517-6161.1972.tb00899.x; S. David Promislow (2015), Fundamentals of Actuarial Mathematics, lifetime failure-time models. Parent topic: Multiplicative baseline hazard, finite at-risk sets, partial likelihood, censored selection, score derivatives and survival prediction. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://doi.org/10.1111/j.2517-6161.1972.tb00899.x

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Definitions.hex_6f.hex_9e.Def_actuarial_cxSurvival

namespace ActuarialValuation

theorem cxSurvival_le_one (H beta z : ℝ) (hH : 0≤H) : cxSurvival H beta z≤1 := by sorry

end ActuarialValuation

-- Prove2me | Theorems.hex_a1.hex_d0.Thm_ActuarialValuation_cxObservedEvents_subset
-- name    : ActuarialValuation.cxObservedEvents_subset
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T18:12:05.843792+00:00
-- url     : https://prove2.me/theorems/a1d0cfe6-5a61-4f93-9d48-cb34370ff09c
-- title:
--   Censored risk sets and event conditional likelihood: cxObservedEvents_subset
-- statement:
--   Censoring removes observed events without adding deaths. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   L(\beta)=\prod_{i\in D}\frac{e^{\beta z_i}}{\sum_{j\in R(t_i)}e^{\beta z_j}}
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 190. D. R. Cox (1972), Regression Models and Life-Tables, Journal of the Royal Statistical Society B 34:187–202, https://doi.org/10.1111/j.2517-6161.1972.tb00899.x; S. David Promislow (2015), Fundamentals of Actuarial Mathematics, lifetime failure-time models. Parent topic: Multiplicative baseline hazard, finite at-risk sets, partial likelihood, censored selection, score derivatives and survival prediction. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://doi.org/10.1111/j.2517-6161.1972.tb00899.x

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Definitions.hex_32.hex_a1.Def_actuarial_cxObservedEvents

namespace ActuarialValuation

theorem cxObservedEvents_subset {n : ℕ} (fail censored : Finset (Fin n)) : cxObservedEvents fail censored ⊆ fail := by sorry

end ActuarialValuation

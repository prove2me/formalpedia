-- Prove2me | Theorems.hex_c6.hex_57.Thm_ActuarialValuation_cxPartialLikelihood_baseline_free
-- name    : ActuarialValuation.cxPartialLikelihood_baseline_free
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T18:20:11.353159+00:00
-- url     : https://prove2.me/theorems/c6574a1f-8f5d-4826-9c17-0fdabb7dfff8
-- title:
--   Log-partial likelihood, weighted risk scores and inference: cxPartialLikelihood_baseline_free
-- statement:
--   Conditioning on the observed death eliminates an arbitrary nonzero baseline hazard if the set is nonempty. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   U(\beta)=\sum_{i\in D}\left(z_i-\frac{\sum_{j\in R_i}z_je^{\beta z_j}}{\sum_{j\in R_i}e^{\beta z_j}}\right)
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 190. D. R. Cox (1972), Regression Models and Life-Tables, Journal of the Royal Statistical Society B 34:187–202, https://doi.org/10.1111/j.2517-6161.1972.tb00899.x; S. David Promislow (2015), Fundamentals of Actuarial Mathematics, lifetime failure-time models. Parent topic: Multiplicative baseline hazard, finite at-risk sets, partial likelihood, censored selection, score derivatives and survival prediction. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://doi.org/10.1111/j.2517-6161.1972.tb00899.x

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Definitions.hex_73.hex_2b.Def_actuarial_cxHazard
import Definitions.hex_a5.hex_54.Def_actuarial_cxEventShare

namespace ActuarialValuation

theorem cxPartialLikelihood_baseline_free {n : ℕ} (beta base : ℝ) (risk : Finset (Fin n)) (z : Fin n → ℝ) (i : Fin n) (hb : base≠0) : (cxHazard base beta (z i))/(∑ j ∈ risk, cxHazard base beta (z j))=cxEventShare beta risk z i := by sorry

end ActuarialValuation

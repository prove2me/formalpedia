-- Prove2me | Theorems.hex_cb.hex_52.Thm_ActuarialValuation_ipGeo_zero
-- name    : ActuarialValuation.ipGeo_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T18:05:24.492979+00:00
-- url     : https://prove2.me/theorems/cb52775e-b38a-4e32-a60c-960b09c11f7b
-- title:
--   Countably infinite count laws and convolution powers: ipGeo_zero
-- statement:
--   Geometric count zero atom. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   p_n^{\mathrm{Poi}}=e^{-\lambda}\frac{\lambda^n}{n!}
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 22. Harry H. Panjer (1981), Recursive Evaluation of a Family of Compound Distributions, https://doi.org/10.1017/S0515036100006796; Sundt and Jewell (1981), Further Results, https://doi.org/10.1017/S0515036100006802; Promislow (2015), Fundamentals of Actuarial Mathematics, chapter 21. Parent topic: Poisson and geometric count laws, infinite frequency-severity convolution, analytic probability generating functions and corrected aggregate recursions. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.casact.org/abstract/recursive-evaluation-family-compound-distributions

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Definitions.hex_d0.hex_80.Def_actuarial_ipGeo

namespace ActuarialValuation

theorem ipGeo_zero (q : ℝ) : ipGeo q 0=1-q := by sorry

end ActuarialValuation

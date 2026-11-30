-- Prove2me | Theorems.hex_c6.hex_48.Thm_ActuarialValuation_jlOutcomeBenefit_onlyY
-- name    : ActuarialValuation.jlOutcomeBenefit_onlyY
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T19:06:45.429119+00:00
-- url     : https://prove2.me/theorems/c6482ad8-3660-4b17-9804-abb4aad319c6
-- title:
--   Outcome-dependent reserves, benefits and death strain: jlOutcomeBenefit_onlyY
-- statement:
--   The second-only survivor state's death benefit is valued separately. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   D_{s}=B_s+V_s-(V_0+P)(1+i)
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 132. Dickson, Hardy and Waters (2020), Actuarial Mathematics for Life Contingent Risks, multiple life insurance and reserves, https://www.cambridge.org/core/books/actuarial-mathematics-for-life-contingent-risks/; S. D. Promislow (2015), Fundamentals of Actuarial Mathematics, multiple-life theory. Parent topic: Independent joint-life outcome probabilities, distinct survivors' reserves, outcome-specific death strain and mortality profit reconciliation with guaranteed reversionary benefits. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.cambridge.org/core/books/actuarial-mathematics-for-life-contingent-risks/

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Definitions.hex_14.hex_7d.Def_actuarial_jlOutcomeBenefit

namespace ActuarialValuation

theorem jlOutcomeBenefit_onlyY (a b c d : ℝ) : jlOutcomeBenefit a b c d 2=c := by sorry

end ActuarialValuation

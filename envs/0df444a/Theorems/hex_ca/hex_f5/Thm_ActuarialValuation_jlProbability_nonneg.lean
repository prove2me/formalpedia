-- Prove2me | Theorems.hex_ca.hex_f5.Thm_ActuarialValuation_jlProbability_nonneg
-- name    : ActuarialValuation.jlProbability_nonneg
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T19:05:16.111456+00:00
-- url     : https://prove2.me/theorems/caf5fb18-7693-4ad1-97b9-f3739a55a228
-- title:
--   Independent joint-life outcomes and probabilities: jlProbability_nonneg
-- statement:
--   Each valid joint-life outcome has nonnegative mass. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   p_{xy}=p_xp_y,\quad p_{x\dagger y}=(1-p_x)p_y
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 132. Dickson, Hardy and Waters (2020), Actuarial Mathematics for Life Contingent Risks, multiple life insurance and reserves, https://www.cambridge.org/core/books/actuarial-mathematics-for-life-contingent-risks/; S. D. Promislow (2015), Fundamentals of Actuarial Mathematics, multiple-life theory. Parent topic: Independent joint-life outcome probabilities, distinct survivors' reserves, outcome-specific death strain and mortality profit reconciliation with guaranteed reversionary benefits. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.cambridge.org/core/books/actuarial-mathematics-for-life-contingent-risks/

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Definitions.hex_7a.hex_ed.Def_actuarial_jlProbability

namespace ActuarialValuation

theorem jlProbability_nonneg (px py : ℝ) (hx0 : 0≤px) (hx1 : px≤1) (hy0 : 0≤py) (hy1 : py≤1) (s : Fin 4) : 0≤jlProbability px py s := by sorry

end ActuarialValuation

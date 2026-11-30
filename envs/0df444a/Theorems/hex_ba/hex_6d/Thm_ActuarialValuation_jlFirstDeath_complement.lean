-- Prove2me | Theorems.hex_ba.hex_6d.Thm_ActuarialValuation_jlFirstDeath_complement
-- name    : ActuarialValuation.jlFirstDeath_complement
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T19:04:20.492692+00:00
-- url     : https://prove2.me/theorems/ba6dc315-c527-45d9-b361-8b6a56c46b2c
-- title:
--   Independent joint-life outcomes and probabilities: jlFirstDeath_complement
-- statement:
--   No-death and first-death probabilities partition the year. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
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
import Definitions.hex_08.hex_97.Def_actuarial_jlBothAlive
import Definitions.hex_5b.hex_af.Def_actuarial_jlFirstDeath

namespace ActuarialValuation

theorem jlFirstDeath_complement (px py : ℝ) : jlFirstDeath px py+jlBothAlive px py=1 := by sorry

end ActuarialValuation

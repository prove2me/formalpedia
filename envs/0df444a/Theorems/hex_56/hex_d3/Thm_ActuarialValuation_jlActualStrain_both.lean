-- Prove2me | Theorems.hex_56.hex_d3.Thm_ActuarialValuation_jlActualStrain_both
-- name    : ActuarialValuation.jlActualStrain_both
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T19:08:34.895989+00:00
-- url     : https://prove2.me/theorems/56d3223b-962c-4dc0-87e3-afbd2c77574b
-- title:
--   Joint mortality profit and limited-contingent survivor benefits: jlActualStrain_both
-- statement:
--   Both alive state has its own observed reserve charge. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   \Pi_{\text{mort}}=\sum_s p_s D_s-D_{\text{observed}}
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 132. Dickson, Hardy and Waters (2020), Actuarial Mathematics for Life Contingent Risks, multiple life insurance and reserves, https://www.cambridge.org/core/books/actuarial-mathematics-for-life-contingent-risks/; S. D. Promislow (2015), Fundamentals of Actuarial Mathematics, multiple-life theory. Parent topic: Independent joint-life outcome probabilities, distinct survivors' reserves, outcome-specific death strain and mortality profit reconciliation with guaranteed reversionary benefits. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.cambridge.org/core/books/actuarial-mathematics-for-life-contingent-risks/

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Definitions.hex_da.hex_3b.Def_actuarial_jlStateStrain
import Definitions.hex_92.hex_e7.Def_actuarial_jlActualStrain

namespace ActuarialValuation

theorem jlActualStrain_both (pay next : Fin 4 → ℝ) (available : ℝ) : jlActualStrain 0 pay next available=jlStateStrain (pay 0) (next 0) available := by sorry

end ActuarialValuation

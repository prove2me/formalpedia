-- Prove2me | Theorems.hex_d7.hex_3f.Thm_ActuarialValuation_jlMortalityProfit_zero_in_exact_state
-- name    : ActuarialValuation.jlMortalityProfit_zero_in_exact_state
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T19:09:57.202172+00:00
-- url     : https://prove2.me/theorems/d73f54e7-3276-4296-9bb9-397720345ff5
-- title:
--   Joint mortality profit and limited-contingent survivor benefits: jlMortalityProfit_zero_in_exact_state
-- statement:
--   An observed strain equal to expected strain yields zero mortality profit. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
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
import Definitions.hex_49.hex_97.Def_actuarial_jlExpectedStrain
import Definitions.hex_92.hex_e7.Def_actuarial_jlActualStrain
import Definitions.hex_c6.hex_42.Def_actuarial_jlMortalityProfit

namespace ActuarialValuation

theorem jlMortalityProfit_zero_in_exact_state (px py : ℝ) (pay next : Fin 4 → ℝ) (available : ℝ) (s : Fin 4) (h : jlExpectedStrain px py pay next available=jlActualStrain s pay next available) : jlMortalityProfit px py pay next available s=0 := by sorry

end ActuarialValuation

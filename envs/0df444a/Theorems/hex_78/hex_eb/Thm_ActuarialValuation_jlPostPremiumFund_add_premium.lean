-- Prove2me | Theorems.hex_78.hex_eb.Thm_ActuarialValuation_jlPostPremiumFund_add_premium
-- name    : ActuarialValuation.jlPostPremiumFund_add_premium
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T19:07:19.890974+00:00
-- url     : https://prove2.me/theorems/78ebae4c-b291-4331-b9f4-3dae975eaf6a
-- title:
--   Outcome-dependent reserves, benefits and death strain: jlPostPremiumFund_add_premium
-- statement:
--   A larger premium is accumulated by the annual gross return. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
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
import Definitions.hex_c7.hex_9e.Def_actuarial_jlPostPremiumFund

namespace ActuarialValuation

theorem jlPostPremiumFund_add_premium (reserve a b interest : ℝ) : jlPostPremiumFund reserve (a+b) interest=jlPostPremiumFund reserve a interest+b*(1+interest) := by sorry

end ActuarialValuation

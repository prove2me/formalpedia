-- Prove2me | Theorems.hex_be.hex_7a.Thm_ActuarialValuation_cm1UDDFractionalSurvival_zero
-- name    : ActuarialValuation.cm1UDDFractionalSurvival_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-09T21:57:20.251471+00:00
-- url     : https://prove2.me/theorems/be7a5fcc-87be-4261-a28d-399ed1a31d82
-- title:
--   Select, UDD and constant force: cm1UDDFractionalSurvival_zero
-- statement:
--   UDD fractional survival equals one at the start of a year. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived CM1 mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   {}_0p_x=1
--   $$
-- source:
--   Original derived formalisation, CM1_new_formula.pdf page 6. Institute and Faculty of Actuaries, CM1 2026 syllabus, Section 3, https://actuaries.org.uk/media/yfnkmkbq/cm1_syllabus-2026-_final-proof.pdf; Dickson, Hardy and Waters, Actuarial Mathematics for Life Contingent Risks (2009), chapters 3 and 8, https://www.cambridge.org/core/books/actuarial-mathematics-for-life-contingent-risks/51C0B04099D4DE1D1DDEF9551024133B/listing; CM1_new_formula.pdf (user study notes), pages 5–8. Parent topic: CM1 survival probabilities, life tables, UDD/constant force, select mortality, joint and last survivor benefits, reversionary annuities. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Definitions.hex_ea.hex_c4.Def_actuarial_cm1UDDFractionalSurvival

namespace ActuarialValuation

theorem cm1UDDFractionalSurvival_zero (p : ℝ) : cm1UDDFractionalSurvival p 0 = 1 := by sorry

end ActuarialValuation

-- Prove2me | Theorems.hex_d8.hex_1e.Thm_ActuarialValuation_cm1AnnuityImmediate_zero
-- name    : ActuarialValuation.cm1AnnuityImmediate_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-09T21:51:15.256679+00:00
-- url     : https://prove2.me/theorems/d81e6b93-4e50-449f-b545-81aa6624cdbb
-- title:
--   Annuity certain identities: cm1AnnuityImmediate_zero
-- statement:
--   Zero arrears payments have zero expected present value. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived CM1 mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   a_0=0
--   $$
-- source:
--   Original derived formalisation, CM1_new_formula.pdf page 3. Institute and Faculty of Actuaries, CM1 2026 syllabus, Sections 1–2, https://actuaries.org.uk/media/yfnkmkbq/cm1_syllabus-2026-_final-proof.pdf; CM1_new_formula.pdf (user study notes), pages 1–4; standard actuarial financial mathematics and Redington local immunisation. Parent topic: CM1 financial mathematics: compound rates, annuity-certain, loan amortisation, bond discounting, duration, convexity and local Redington immunisation. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Definitions.hex_43.hex_a8.Def_actuarial_cm1AnnuityImmediate

namespace ActuarialValuation

theorem cm1AnnuityImmediate_zero (i : ℝ) : cm1AnnuityImmediate i 0 = 0 := by sorry

end ActuarialValuation

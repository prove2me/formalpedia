-- Prove2me | Theorems.hex_75.hex_91.Thm_ActuarialValuation_cm1Accum_zero
-- name    : ActuarialValuation.cm1Accum_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-09T21:39:02.941442+00:00
-- url     : https://prove2.me/theorems/7591e5f2-145f-4657-9593-85893b00bc29
-- title:
--   Interest rate algebra: cm1Accum_zero
-- statement:
--   Accumulation over no elapsed years is exactly unity. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived CM1 mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   a_0=1
--   $$
-- source:
--   Original derived formalisation, CM1_new_formula.pdf page 2. Institute and Faculty of Actuaries, CM1 2026 syllabus, Sections 1–2, https://actuaries.org.uk/media/yfnkmkbq/cm1_syllabus-2026-_final-proof.pdf; CM1_new_formula.pdf (user study notes), pages 1–4; standard actuarial financial mathematics and Redington local immunisation. Parent topic: CM1 financial mathematics: compound rates, annuity-certain, loan amortisation, bond discounting, duration, convexity and local Redington immunisation. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Definitions.hex_c4.hex_7b.Def_actuarial_cm1Accum

namespace ActuarialValuation

theorem cm1Accum_zero (i : ℝ) : cm1Accum i 0 = 1 := by sorry

end ActuarialValuation

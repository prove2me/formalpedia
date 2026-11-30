-- Prove2me | Theorems.hex_8b.hex_c8.Thm_ActuarialValuation_cm1DurationNumerator_nonneg
-- name    : ActuarialValuation.cm1DurationNumerator_nonneg
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-09T21:59:34.469283+00:00
-- url     : https://prove2.me/theorems/8bc825be-921d-4a57-8c7f-077eda598700
-- title:
--   Bond pricing and immunisation: cm1DurationNumerator_nonneg
-- statement:
--   Discounted time weights preserve nonnegative monetary cashflows. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived CM1 mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   D_{\rm num}\ge0
--   $$
-- source:
--   Original derived formalisation, CM1_new_formula.pdf page 4. Institute and Faculty of Actuaries, CM1 2026 syllabus, Sections 1–2, https://actuaries.org.uk/media/yfnkmkbq/cm1_syllabus-2026-_final-proof.pdf; CM1_new_formula.pdf (user study notes), pages 1–4; standard actuarial financial mathematics and Redington local immunisation. Parent topic: CM1 financial mathematics: compound rates, annuity-certain, loan amortisation, bond discounting, duration, convexity and local Redington immunisation. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Definitions.hex_de.hex_8c.Def_actuarial_cm1DurationNumerator

namespace ActuarialValuation

theorem cm1DurationNumerator_nonneg (c : ℕ → ℝ) (n : ℕ) (i : ℝ) (hi : -1 < i) (hc : ∀ k ∈ Finset.range n, 0 ≤ c k) : 0 ≤ cm1DurationNumerator c n i := by sorry

end ActuarialValuation

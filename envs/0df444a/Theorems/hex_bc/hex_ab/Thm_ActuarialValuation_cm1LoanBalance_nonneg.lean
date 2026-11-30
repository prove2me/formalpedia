-- Prove2me | Theorems.hex_bc.hex_ab.Thm_ActuarialValuation_cm1LoanBalance_nonneg
-- name    : ActuarialValuation.cm1LoanBalance_nonneg
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-09T21:57:48.497625+00:00
-- url     : https://prove2.me/theorems/bcab29b4-4621-4485-8be9-d1c27e19f47a
-- title:
--   General cashflows and loan balances: cm1LoanBalance_nonneg
-- statement:
--   Remaining positive scheduled loan payments have nonnegative prospective value. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived CM1 mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   B_t\ge0
--   $$
-- source:
--   Original derived formalisation, CM1_new_formula.pdf page 3. Institute and Faculty of Actuaries, CM1 2026 syllabus, Sections 1–2, https://actuaries.org.uk/media/yfnkmkbq/cm1_syllabus-2026-_final-proof.pdf; CM1_new_formula.pdf (user study notes), pages 1–4; standard actuarial financial mathematics and Redington local immunisation. Parent topic: CM1 financial mathematics: compound rates, annuity-certain, loan amortisation, bond discounting, duration, convexity and local Redington immunisation. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Definitions.hex_73.hex_42.Def_actuarial_cm1LoanBalance

namespace ActuarialValuation

theorem cm1LoanBalance_nonneg (c : ℕ → ℝ) (n t : ℕ) (i : ℝ) (hi : -1 < i) (hc : ∀ k ∈ Finset.range n, 0 ≤ c k) : 0 ≤ cm1LoanBalance c n t i := by sorry

end ActuarialValuation

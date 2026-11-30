-- Prove2me | Theorems.hex_d8.hex_c5.Thm_ActuarialValuation_cm1ExpectedExpensePV_nonneg
-- name    : ActuarialValuation.cm1ExpectedExpensePV_nonneg
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-09T21:55:15.805977+00:00
-- url     : https://prove2.me/theorems/d8c5b733-6cd6-4b9b-ab30-37a985549407
-- title:
--   Gross premium equivalence: cm1ExpectedExpensePV_nonneg
-- statement:
--   Expected present value of nonnegative expenses is nonnegative. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived CM1 mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   E\ge0
--   $$
-- source:
--   Original derived formalisation, CM1_new_formula.pdf page 8. Institute and Faculty of Actuaries, CM1 2026 syllabus, Section 4, https://actuaries.org.uk/media/yfnkmkbq/cm1_syllabus-2026-_final-proof.pdf; Dickson, Hardy and Waters (2009), chapters 7 and 11, Emerging costs for traditional life insurance, https://doi.org/10.1017/CBO9780511800146.012; CM1_new_formula.pdf (user study notes), pages 8–11. Parent topic: CM1 prospective/retrospective life reserves, financial profit signatures, projected cashflow models, unit-linked non-unit zeroisation. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_17.hex_b6.Def_actuarial_cm1ExpectedExpensePV

namespace ActuarialValuation

theorem cm1ExpectedExpensePV_nonneg (e d p : ℕ → ℝ) (N : ℕ) (he : ∀ t ∈ Finset.range N, 0 ≤ e t) (hd : ∀ t ∈ Finset.range N, 0 ≤ d t) (hp : ∀ t ∈ Finset.range N, 0 ≤ p t) : 0 ≤ cm1ExpectedExpensePV e d p N := by sorry

end ActuarialValuation

-- Prove2me | Theorems.hex_b1.hex_5a.Thm_ActuarialValuation_cm1NonUnitCashflow_claims_antitone
-- name    : ActuarialValuation.cm1NonUnitCashflow_claims_antitone
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-09T21:59:16.254988+00:00
-- url     : https://prove2.me/theorems/b15a21cd-4abc-435e-bfb7-f08aedc404c1
-- title:
--   Projected profits and unit-linked funds: cm1NonUnitCashflow_claims_antitone
-- statement:
--   Larger projected claim outgo cannot improve net non-unit profit cashflow. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived CM1 mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   B_1\le B_2\Longrightarrow c(B_2)\le c(B_1)
--   $$
-- source:
--   Original derived formalisation, CM1_new_formula.pdf page 10. Institute and Faculty of Actuaries, CM1 2026 syllabus, Section 4, https://actuaries.org.uk/media/yfnkmkbq/cm1_syllabus-2026-_final-proof.pdf; Dickson, Hardy and Waters (2009), chapters 7 and 11, Emerging costs for traditional life insurance, https://doi.org/10.1017/CBO9780511800146.012; CM1_new_formula.pdf (user study notes), pages 8–11. Parent topic: CM1 prospective/retrospective life reserves, financial profit signatures, projected cashflow models, unit-linked non-unit zeroisation. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_b3.hex_b0.Def_actuarial_cm1NonUnitCashflow

namespace ActuarialValuation

theorem cm1NonUnitCashflow_claims_antitone (P C E B₁ B₂ : ℝ) (h : B₁ ≤ B₂) : cm1NonUnitCashflow P C E B₂ ≤ cm1NonUnitCashflow P C E B₁ := by sorry

end ActuarialValuation

-- Prove2me | Theorems.hex_65.hex_7d.Thm_ActuarialValuation_cm1PensionCapitalValue_add
-- name    : ActuarialValuation.cm1PensionCapitalValue_add
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-09T22:52:03.115706+00:00
-- url     : https://prove2.me/theorems/657d73ac-297e-4afc-a6ad-f0cda70b58bd
-- title:
--   Pension accrual and valuation: cm1PensionCapitalValue_add
-- statement:
--   Pension capitalisation is additive for benefits valued on one annuity factor. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived CM1 mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   V(p+q)=V(p)+V(q)
--   $$
-- source:
--   Original derived result. Dickson, Hardy and Waters (2009), Pension Mathematics, Chapter 9, printed page 291, salary scale and benefit accrual. Dickson, Hardy and Waters, Actuarial Mathematics for Life Contingent Risks (2009), Chapter 9, salary scale and pension mathematics, https://doi.org/10.1017/CBO9780511800146; pension accrual formula and CARE benefits, https://api.pageplace.de/preview/DT0400.9781108787406_A49239377/preview-9781108787406_A49239377.pdf; IFoA CM1 2026 syllabus, https://actuaries.org.uk/media/yfnkmkbq/cm1_syllabus-2026-_final-proof.pdf. Parent topic: CM1 pension funding, salary scale projected unit credit, final salary, CARE and terminal value of defined contributions. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_04.hex_79.Def_actuarial_cm1PensionCapitalValue

namespace ActuarialValuation

theorem cm1PensionCapitalValue_add (p q a : ℝ) : cm1PensionCapitalValue (p+q) a = cm1PensionCapitalValue p a + cm1PensionCapitalValue q a := by sorry

end ActuarialValuation

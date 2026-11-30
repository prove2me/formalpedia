-- Prove2me | Theorems.hex_9e.hex_27.Thm_ActuarialValuation_cm1AccruedCARE_add_last
-- name    : ActuarialValuation.cm1AccruedCARE_add_last
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-09T22:50:30.952423+00:00
-- url     : https://prove2.me/theorems/9e277efd-89ef-45f4-b92b-9cf77ef0a8b5
-- title:
--   Pension accrual and valuation: cm1AccruedCARE_add_last
-- statement:
--   Appending one revalued accrual year adds its own monetary benefit slice. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived CM1 mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   B_{n+1}=B_n+\alpha S_n R_n
--   $$
-- source:
--   Original derived result. Dickson, Hardy and Waters (2009), Pension Mathematics, Chapter 9, printed page 291, salary scale and benefit accrual. Dickson, Hardy and Waters, Actuarial Mathematics for Life Contingent Risks (2009), Chapter 9, salary scale and pension mathematics, https://doi.org/10.1017/CBO9780511800146; pension accrual formula and CARE benefits, https://api.pageplace.de/preview/DT0400.9781108787406_A49239377/preview-9781108787406_A49239377.pdf; IFoA CM1 2026 syllabus, https://actuaries.org.uk/media/yfnkmkbq/cm1_syllabus-2026-_final-proof.pdf. Parent topic: CM1 pension funding, salary scale projected unit credit, final salary, CARE and terminal value of defined contributions. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_35.hex_c8.Def_actuarial_cm1AccruedCARE

namespace ActuarialValuation

theorem cm1AccruedCARE_add_last (salary revalue : ℕ → ℝ) (n : ℕ) (a : ℝ) : cm1AccruedCARE salary revalue (n+1) a = cm1AccruedCARE salary revalue n a + a * salary n * revalue n := by sorry

end ActuarialValuation

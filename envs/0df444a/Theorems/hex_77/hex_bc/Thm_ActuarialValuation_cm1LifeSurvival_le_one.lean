-- Prove2me | Theorems.hex_77.hex_bc.Thm_ActuarialValuation_cm1LifeSurvival_le_one
-- name    : ActuarialValuation.cm1LifeSurvival_le_one
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-09T21:53:59.117887+00:00
-- url     : https://prove2.me/theorems/77bc562c-7dc3-43b2-ad36-f1eea7063774
-- title:
--   Life tables and survival composition: cm1LifeSurvival_le_one
-- statement:
--   A decreasing life-table survivor count cannot yield a survival probability above unity. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived CM1 mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   {}_np_x\le1
--   $$
-- source:
--   Original derived formalisation, CM1_new_formula.pdf page 5. Institute and Faculty of Actuaries, CM1 2026 syllabus, Section 3, https://actuaries.org.uk/media/yfnkmkbq/cm1_syllabus-2026-_final-proof.pdf; Dickson, Hardy and Waters, Actuarial Mathematics for Life Contingent Risks (2009), chapters 3 and 8, https://www.cambridge.org/core/books/actuarial-mathematics-for-life-contingent-risks/51C0B04099D4DE1D1DDEF9551024133B/listing; CM1_new_formula.pdf (user study notes), pages 5–8. Parent topic: CM1 survival probabilities, life tables, UDD/constant force, select mortality, joint and last survivor benefits, reversionary annuities. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Definitions.hex_95.hex_97.Def_actuarial_cm1LifeSurvival

namespace ActuarialValuation

theorem cm1LifeSurvival_le_one (l : ℕ → ℝ) (x n : ℕ) (hl : 0 < l x) (hle : l (x+n) ≤ l x) : cm1LifeSurvival l x n ≤ 1 := by sorry

end ActuarialValuation

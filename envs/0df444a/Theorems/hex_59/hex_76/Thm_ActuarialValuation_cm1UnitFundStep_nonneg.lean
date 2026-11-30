-- Prove2me | Theorems.hex_59.hex_76.Thm_ActuarialValuation_cm1UnitFundStep_nonneg
-- name    : ActuarialValuation.cm1UnitFundStep_nonneg
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-09T21:58:55.397982+00:00
-- url     : https://prove2.me/theorems/597629f4-a484-4933-b0a0-1bb9ca08e69c
-- title:
--   Projected profits and unit-linked funds: cm1UnitFundStep_nonneg
-- statement:
--   A nonnegative post-charge fund with nonnegative gross growth remains nonnegative. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived CM1 mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   U+P-C\ge0,\ j\ge-1\Longrightarrow U_{t+1}\ge0
--   $$
-- source:
--   Original derived formalisation, CM1_new_formula.pdf page 10. Institute and Faculty of Actuaries, CM1 2026 syllabus, Section 4, https://actuaries.org.uk/media/yfnkmkbq/cm1_syllabus-2026-_final-proof.pdf; Dickson, Hardy and Waters (2009), chapters 7 and 11, Emerging costs for traditional life insurance, https://doi.org/10.1017/CBO9780511800146.012; CM1_new_formula.pdf (user study notes), pages 8–11. Parent topic: CM1 prospective/retrospective life reserves, financial profit signatures, projected cashflow models, unit-linked non-unit zeroisation. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_d6.hex_98.Def_actuarial_cm1UnitFundStep

namespace ActuarialValuation

theorem cm1UnitFundStep_nonneg (U P C j : ℝ) (h : 0 ≤ U+P-C) (hj : -1 ≤ j) : 0 ≤ cm1UnitFundStep U P C j := by sorry

end ActuarialValuation

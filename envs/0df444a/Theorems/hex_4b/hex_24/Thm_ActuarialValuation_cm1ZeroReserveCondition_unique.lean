-- Prove2me | Theorems.hex_4b.hex_24.Thm_ActuarialValuation_cm1ZeroReserveCondition_unique
-- name    : ActuarialValuation.cm1ZeroReserveCondition_unique
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-09T22:41:07.28099+00:00
-- url     : https://prove2.me/theorems/4b24f695-44fe-4f94-a5b2-1ae12c87dee3
-- title:
--   Backwards non-unit zeroisation: cm1ZeroReserveCondition_unique
-- statement:
--   The terminal condition and deterministic backwards reserve recursion uniquely determine every pre-terminal reserve. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived CM1 mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   R,\ Q\text{ both satisfy backwards recursion}\Longrightarrow R_t=Q_t
--   $$
-- source:
--   Original derived formalisation, CM1_new_formula.pdf page 11. Institute and Faculty of Actuaries, CM1 2026 syllabus, Section 4, https://actuaries.org.uk/media/yfnkmkbq/cm1_syllabus-2026-_final-proof.pdf; Dickson, Hardy and Waters (2009), chapters 7 and 11, Emerging costs for traditional life insurance, https://doi.org/10.1017/CBO9780511800146.012; CM1_new_formula.pdf (user study notes), pages 8–11. Parent topic: CM1 prospective/retrospective life reserves, financial profit signatures, projected cashflow models, unit-linked non-unit zeroisation. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_b6.hex_be.Def_actuarial_cm1ZeroReserveCondition

namespace ActuarialValuation

theorem cm1ZeroReserveCondition_unique (c s g R Q : ℕ → ℝ) (N t : ℕ) (hR : cm1ZeroReserveCondition c s g R N) (hQ : cm1ZeroReserveCondition c s g Q N) (ht : t ≤ N) : R t = Q t := by sorry

end ActuarialValuation

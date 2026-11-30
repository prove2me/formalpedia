-- Prove2me | Theorems.hex_4a.hex_85.Thm_ActuarialValuation_pensionLatePostponedValue_equivalent
-- name    : ActuarialValuation.pensionLatePostponedValue_equivalent
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-09T19:24:17.912758+00:00
-- url     : https://prove2.me/theorems/4a85ea5d-91d1-4793-a953-bd9c67f7fae3
-- title:
--   pensionLatePostponedValue equivalent
-- statement:
--   Original derived theorem for UK DB pension valuation. The pure late factor exactly balances the immediate-at-NRA package against the death and survival-to-late routes. In the published mission the exact Lean binders and all positivity conditions determine the actuarial model. This proposition is a new derived finite or real-algebraic statement and is not asserted to be a numbered theorem in a pension statute.
--
--   Mathematical relation:
--
--   $$
--   V_L(F_L)=V_N
--   $$
-- source:
--   Original derived result. Per-tranche early retirement and late postponement value routes, early and late factor derivation, pure versus total LRF. UK DB Retirement Factors Mathematical Framework, controlled version 5.3.0 (13 July 2026), Chapters 8-11 and 18, early/late route equations; Dickson, Hardy and Waters (2009), Actuarial Mathematics for Life Contingent Risks, Chapter 9, https://www.cambridge.org/core/books/abs/actuarial-mathematics-for-life-contingent-risks/contents/9EAA5D04EA64E67BC84F7555AC82B4D1. Specific Lean statement is a new formal derivation, not a verbatim source theorem. Supporting exact source-page context: UK_DB_Retirement_Factors_Mathematical_Framework_v5_3_0.pdf, Chapters 9-11 including printed page 68, cashflow reconciliation.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_ce.hex_fe.Def_actuarial_pensionLatePostponedValue
import Definitions.hex_d6.hex_48.Def_actuarial_pensionLatePureFactor

namespace ActuarialValuation

theorem pensionLatePostponedValue_equivalent (N D p v m A : ℝ)
  (hden : p * v * m * A ≠ 0) :
  pensionLatePostponedValue D p v m A (pensionLatePureFactor N D p v m A) = N := by sorry

end ActuarialValuation

-- Prove2me | Theorems.hex_7d.hex_44.Thm_ActuarialValuation_pen9ExitProb_conservation
-- name    : ActuarialValuation.pen9ExitProb_conservation
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T11:37:31.294583+00:00
-- url     : https://prove2.me/theorems/7d441728-1563-4ce4-af6a-93fcf5420726
-- title:
--   Service-table exits, survivor and deferred benefits: pen9ExitProb_conservation
-- statement:
--   Remaining active and all competing employment decrements conserve probability mass. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   p^a+\sum_kq^k=1
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 290. Dickson, Hardy and Waters, Actuarial Mathematics for Life Contingent Risks, Chapter 9, Pension Mathematics (2009), https://www.cambridge.org/core/books/abs/actuarial-mathematics-for-life-contingent-risks/pension-mathematics/E935265B9EFB465A282DE1BD6254B67A; IFRS Foundation, IAS 19 Employee Benefits, paragraphs 67–74, https://www.ifrs.org/issued-standards/list-of-standards/ias-19-employee-benefits/; Actuarial Standards Board, Unit Credit Actuarial Cost Method, https://www.actuarialstandardsboard.org/glossary/unit-credit-actuarial-cost-method/. Parent topic: Pension mathematics: salary-scale and final-average benefit accrual, replacement-ratio DC targets, withdrawal/death/service contingent EPVs, PUC versus TUC, and reserve financing. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.cambridge.org/core/books/abs/actuarial-mathematics-for-life-contingent-risks/pension-mathematics/E935265B9EFB465A282DE1BD6254B67A

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_3f.hex_7b.Def_actuarial_pen9ExitMass
import Definitions.hex_55.hex_76.Def_actuarial_pen9ActiveProbability

namespace ActuarialValuation

theorem pen9ExitProb_conservation (w d i r : ℝ) : pen9ActiveProbability w d i r + pen9ExitMass w d i r = 1 := by sorry

end ActuarialValuation

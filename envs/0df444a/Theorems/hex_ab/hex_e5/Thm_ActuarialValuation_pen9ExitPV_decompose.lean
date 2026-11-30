-- Prove2me | Theorems.hex_ab.hex_e5.Thm_ActuarialValuation_pen9ExitPV_decompose
-- name    : ActuarialValuation.pen9ExitPV_decompose
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T11:38:09.180089+00:00
-- url     : https://prove2.me/theorems/abe518f7-a98c-41d8-8ed2-5f1e31cc92fe
-- title:
--   Service-table exits, survivor and deferred benefits: pen9ExitPV_decompose
-- statement:
--   Expected exit benefits decompose by cause without double counting competing exits. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   EPV=\sum_k vq^kB_k
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 290. Dickson, Hardy and Waters, Actuarial Mathematics for Life Contingent Risks, Chapter 9, Pension Mathematics (2009), https://www.cambridge.org/core/books/abs/actuarial-mathematics-for-life-contingent-risks/pension-mathematics/E935265B9EFB465A282DE1BD6254B67A; IFRS Foundation, IAS 19 Employee Benefits, paragraphs 67–74, https://www.ifrs.org/issued-standards/list-of-standards/ias-19-employee-benefits/; Actuarial Standards Board, Unit Credit Actuarial Cost Method, https://www.actuarialstandardsboard.org/glossary/unit-credit-actuarial-cost-method/. Parent topic: Pension mathematics: salary-scale and final-average benefit accrual, replacement-ratio DC targets, withdrawal/death/service contingent EPVs, PUC versus TUC, and reserve financing. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.cambridge.org/core/books/abs/actuarial-mathematics-for-life-contingent-risks/pension-mathematics/E935265B9EFB465A282DE1BD6254B67A

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_f4.hex_fb.Def_actuarial_pen9ExitPV

namespace ActuarialValuation

theorem pen9ExitPV_decompose (v w d i r bw bd bi br : ℝ) : pen9ExitPV v w d i r bw bd bi br = v*w*bw + v*d*bd + v*i*bi + v*r*br := by sorry

end ActuarialValuation

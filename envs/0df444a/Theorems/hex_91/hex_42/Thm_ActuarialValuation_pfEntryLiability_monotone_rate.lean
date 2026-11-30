-- Prove2me | Theorems.hex_91.hex_42.Thm_ActuarialValuation_pfEntryLiability_monotone_rate
-- name    : ActuarialValuation.pfEntryLiability_monotone_rate
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T18:01:54.46296+00:00
-- url     : https://prove2.me/theorems/9142bf6e-655c-4432-bc0e-3d0cf99a9eaa
-- title:
--   Entry age, attained age and liability allocation: pfEntryLiability_monotone_rate
-- statement:
--   Higher expected future contributions reduce the entry-age funding liability. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   r_{\text{entry}}=\frac{B_e}{P_e},\qquad L_x=B_x-r_{\text{entry}}P_x
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 7. Institute and Faculty of Actuaries, GN26 Pension Fund Terminology, §§4.5–4.9, https://www.actuaries.org.uk/system/files/documents/pdf/gn26v2-0.pdf; OECD Working Paper, Funding Rules and Actuarial Methods, §§74–76, https://www.oecd.org/content/dam/oecd/en/publications/reports/2006/10/funding-rules-and-actuarial-methods_g17a1941/274307371724.pdf; Actuarial Standards Board ASOP No.4, https://www.actuarialstandardsboard.org/asops/measuring-pension-obligations-determining-pension-plan-costs-contributions/. Parent topic: Entry age and attained age normal costs, aggregate and modified contributions, deficit amortisation and exact funding-surplus rollforward. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.actuaries.org.uk/system/files/documents/pdf/gn26v2-0.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_cb.hex_49.Def_actuarial_pfEntryLiability

namespace ActuarialValuation

theorem pfEntryLiability_monotone_rate (pv payroll rate1 rate2 : ℝ) (hp : 0≤payroll) (h : rate1≤rate2) : pfEntryLiability pv payroll rate2≤pfEntryLiability pv payroll rate1 := by sorry

end ActuarialValuation

-- Prove2me | Theorems.hex_93.hex_33.Thm_ActuarialValuation_pfEntryRate_zero
-- name    : ActuarialValuation.pfEntryRate_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T17:59:34.240739+00:00
-- url     : https://prove2.me/theorems/93333268-b8af-4193-b651-cdf194eaf9e4
-- title:
--   Entry age, attained age and liability allocation: pfEntryRate_zero
-- statement:
--   Zero projected entry benefits require no normal contribution. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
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
import Definitions.hex_a2.hex_d7.Def_actuarial_pfEntryRate

namespace ActuarialValuation

theorem pfEntryRate_zero (p : ℝ) (hp : p≠0) : pfEntryRate 0 p=0 := by sorry

end ActuarialValuation

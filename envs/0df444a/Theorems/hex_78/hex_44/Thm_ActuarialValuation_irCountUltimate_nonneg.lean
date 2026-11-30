-- Prove2me | Theorems.hex_78.hex_44.Thm_ActuarialValuation_irCountUltimate_nonneg
-- name    : ActuarialValuation.irCountUltimate_nonneg
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T19:06:49.232615+00:00
-- url     : https://prove2.me/theorems/7844ad72-1613-4f05-814a-0bec80ddb644
-- title:
--   Average-cost-per-claim projection and reserve reconciliation: irCountUltimate_nonneg
-- statement:
--   Claim-count development gives nonnegative ultimate frequency. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   U_i=N_i^{\text{ult}}A_i^{\text{ult}},\quad R_i=U_i-P_i
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 382. Institute and Faculty of Actuaries, High-level Methods for Incorporating Changing Inflation into Claims Reserve Estimates, https://vle.actuaries.org.uk/pluginfile.php/168696/mod_resource/content/1/Reserving%20During%20Volatile%20Inflation%20v1.9.pdf; IFoA Claims Reserving report, https://www.actuaries.org.uk/system/files/documents/pdf/0353-0413.pdf. Parent topic: Inflation-adjusted incremental triangle with calendar-year indices, de-inflation, development and reinflation; claim-frequency and average-cost ultimate reserve reconciliation. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.actuaries.org.uk/system/files/documents/pdf/0353-0413.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_2e.hex_d7.Def_actuarial_irClaimCountUltimate

namespace ActuarialValuation

theorem irCountUltimate_nonneg (count factor : ℝ) (hc : 0≤count) (hf : 0≤factor) : 0≤irClaimCountUltimate count factor := by sorry

end ActuarialValuation

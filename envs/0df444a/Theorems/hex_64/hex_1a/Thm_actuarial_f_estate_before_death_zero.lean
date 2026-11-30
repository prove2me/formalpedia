-- Prove2me | Theorems.hex_64.hex_1a.Thm_actuarial_f_estate_before_death_zero
-- name    : actuarial_f_estate_before_death_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-26T20:05:19.247109+00:00
-- url     : https://prove2.me/theorems/641a5a07-3528-4fe2-96f8-6e2309aa1da9
-- title:
--   Estate before death zero
-- statement:
--   A guarantee continuation cannot generate estate instalments before or at the member-death reference date.
--
--   The defining or asserted relationship is:
--
--   $$
--   t\le i\Longrightarrow e_i(t)=0
--   $$
-- source:
--   Original derived finite-scenario pension contract mathematics. Independent context: Dickson, Hardy and Waters (2020), Chapters 10 and 11 (contingent pensions and valuation), https://doi.org/10.1017/9781108784184; Promislow (2015), §13.3.1 (DB pensions), §§4.4 and 15.3 (guaranteed and stochastic annuities), https://www.wiley.com/en-us/Fundamentals+of+Actuarial+Mathematics%2C+3rd+Edition-p-9781118782460. The benefit switches, thresholds, annual maxima and survivor endpoints are explicit illustrative contract terms, not claimed textbook quotations or universally prescribed UK rights. The cited Promislow §4.4, guaranteed life annuity payments begins at p. 53; this is contextual source attribution rather than a claim that the custom pension rule occurs verbatim on that page.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_cc.hex_ea.Def_actuarial_f_estateDue

open ActuarialUnderpinsF

theorem actuarial_f_estate_before_death_zero (h r g i t : ℕ) (ht : t ≤ i) :
    estateDue h r g i t = 0 := by sorry

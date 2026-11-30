-- Prove2me | Theorems.hex_c4.hex_fe.Thm_actuarial_f_estate_expiry_exclusive
-- name    : actuarial_f_estate_expiry_exclusive
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-26T20:05:07.922516+00:00
-- url     : https://prove2.me/theorems/c4fe6abc-18fa-4e0d-bbdd-9455838dbe14
-- title:
--   Estate expiry exclusive
-- statement:
--   The estate guarantee ends before its expiry anniversary, so the expiry date does not generate a payment.
--
--   The defining or asserted relationship is:
--
--   $$
--   e_i(r+g)=0
--   $$
-- source:
--   Original derived finite-scenario pension contract mathematics. Independent context: Dickson, Hardy and Waters (2020), Chapters 10 and 11 (contingent pensions and valuation), https://doi.org/10.1017/9781108784184; Promislow (2015), §13.3.1 (DB pensions), §§4.4 and 15.3 (guaranteed and stochastic annuities), https://www.wiley.com/en-us/Fundamentals+of+Actuarial+Mathematics%2C+3rd+Edition-p-9781118782460. The benefit switches, thresholds, annual maxima and survivor endpoints are explicit illustrative contract terms, not claimed textbook quotations or universally prescribed UK rights. The cited Promislow §4.4, guaranteed life annuity payments begins at p. 53; this is contextual source attribution rather than a claim that the custom pension rule occurs verbatim on that page.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_cc.hex_ea.Def_actuarial_f_estateDue

open ActuarialUnderpinsF

theorem actuarial_f_estate_expiry_exclusive (h r g i : ℕ) :
    estateDue h r g i (r + g) = 0 := by sorry

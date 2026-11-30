-- Prove2me | Theorems.hex_80.hex_70.Thm_actuarial_e_schedule_suppresses_intermediate
-- name    : actuarial_e_schedule_suppresses_intermediate
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-18T08:33:11.941551+00:00
-- url     : https://prove2.me/theorems/8070b0cf-1124-4bcd-b1d7-0af073a4abd3
-- title:
--   No unscheduled payment
-- statement:
--   No unscheduled payment. No instalment is priced on a tick that is not a multiple of the payment frequency. All event-year endpoints follow the contract's strict and weak inequalities. Rates and cash amounts are parameterised; this remains an open formal theorem.
--
--   The contractual and mortality relation is:
--
--   $$
--   t\bmod m\neq0\quad\Rightarrow\quad H_m(t)=0
--   $$
--
--   This is an open theorem statement; no formal proof is claimed. Amounts are per instalment or in pounds as appropriate; probabilities are dimensionless and discounts are to valuation.
-- source:
--   Originally derived finite-grid pension contract statement, based on the actuarial context in Chapter 11, p. 423, of Dickson, Hardy and Waters (2020), Actuarial Mathematics for Life Contingent Risks, 3rd ed, Chapters 8–11. https://doi.org/10.1017/9781108784184 Specific benefit switches and endpoint rules are explicit new scheme assumptions, not verbatim textbook results.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_72.hex_df.Def_actuarial_d_onlyY
import Definitions.hex_b0.hex_0a.Def_actuarial_d_mass
import Definitions.hex_bd.hex_63.Def_actuarial_d_valid
import Definitions.hex_92.hex_47.Def_actuarial_d_expect
import Definitions.hex_a9.hex_1b.Def_actuarial_d_alive
import Definitions.hex_11.hex_ba.Def_actuarial_e_scheduled

open ActuarialDeathE

theorem actuarial_e_schedule_suppresses_intermediate (m t : ℕ) (ht : t % m ≠ 0) : scheduled m t = 0 := by sorry

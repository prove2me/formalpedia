-- Prove2me | Theorems.hex_51.hex_88.Thm_actuarial_e_child_due_before_death
-- name    : actuarial_e_child_due_before_death
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-18T20:29:08.239919+00:00
-- url     : https://prove2.me/theorems/5188f224-e33f-4b53-bae1-156be9c531db
-- title:
--   No child continuation instalment before the member's death settlement
-- statement:
--   No child continuation instalment before the member's death settlement. Death-crystallised dependent benefits cannot precede the member-death event and its contractual first payment date. All event-year endpoints follow the contract's strict and weak inequalities. Rates and cash amounts are parameterised; this remains an open formal theorem.
--
--   The contractual and mortality relation is:
--
--   $$
--   t\leq i+1\ \Rightarrow\ C_{\text{child}}=0
--   $$
--
--   This is an open theorem statement; no formal proof is claimed. Amounts are per instalment or in pounds as appropriate; probabilities are dimensionless and discounts are to valuation.
-- source:
--   Originally derived finite-grid pension contract statement, based on the actuarial context in Chapter 9, p. 359, of Dickson, Hardy and Waters (2020), Actuarial Mathematics for Life Contingent Risks, 3rd ed, Chapters 8–11. https://doi.org/10.1017/9781108784184 Specific benefit switches and endpoint rules are explicit new scheme assumptions, not verbatim textbook results.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_72.hex_df.Def_actuarial_d_onlyY
import Definitions.hex_b0.hex_0a.Def_actuarial_d_mass
import Definitions.hex_bd.hex_63.Def_actuarial_d_valid
import Definitions.hex_92.hex_47.Def_actuarial_d_expect
import Definitions.hex_a9.hex_1b.Def_actuarial_d_alive
import Definitions.hex_33.hex_ee.Def_actuarial_e_childDue

open ActuarialDeathE

theorem actuarial_e_child_due_before_death (i j t childAge maximumAge : ℕ) (ht : t ≤ i + 1) : childDue i j t childAge maximumAge = 0 := by sorry

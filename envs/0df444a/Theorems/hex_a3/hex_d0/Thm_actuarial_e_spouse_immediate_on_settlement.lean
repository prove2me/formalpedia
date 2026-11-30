-- Prove2me | Theorems.hex_a3.hex_d0.Thm_actuarial_e_spouse_immediate_on_settlement
-- name    : actuarial_e_spouse_immediate_on_settlement
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-18T19:55:27.197248+00:00
-- url     : https://prove2.me/theorems/a3d0cb76-6810-4cd5-abf9-7eb9db5d1f63
-- title:
--   Immediate survivor instalment at death-settlement tick
-- statement:
--   Immediate survivor instalment at death-settlement tick. An immediate pension may make its first instalment at the next anniversary when the spouse qualifies and survives. All event-year endpoints follow the contract's strict and weak inequalities. Rates and cash amounts are parameterised; this remains an open formal theorem.
--
--   The contractual and mortality relation is:
--
--   $$
--   i<j\ \Rightarrow\ S_{\text{immediate}}(i,j,i+1)=1
--   $$
--
--   This is an open theorem statement; no formal proof is claimed. Amounts are per instalment or in pounds as appropriate; probabilities are dimensionless and discounts are to valuation.
-- source:
--   Originally derived finite-grid pension contract statement, based on the actuarial context in Chapter 10, p. 388, of Dickson, Hardy and Waters (2020), Actuarial Mathematics for Life Contingent Risks, 3rd ed, Chapters 8–11. https://doi.org/10.1017/9781108784184 Specific benefit switches and endpoint rules are explicit new scheme assumptions, not verbatim textbook results.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_72.hex_df.Def_actuarial_d_onlyY
import Definitions.hex_b0.hex_0a.Def_actuarial_d_mass
import Definitions.hex_bd.hex_63.Def_actuarial_d_valid
import Definitions.hex_92.hex_47.Def_actuarial_d_expect
import Definitions.hex_a9.hex_1b.Def_actuarial_d_alive
import Definitions.hex_a7.hex_fd.Def_actuarial_e_spouseDueImmediate

open ActuarialDeathE

theorem actuarial_e_spouse_immediate_on_settlement (i j : ℕ) (hj : i < j) : spouseDueImmediate i j (i + 1) = 1 := by sorry

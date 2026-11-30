-- Prove2me | Theorems.hex_8d.hex_2e.Thm_actuarial_e_qualified_spouse_none
-- name    : actuarial_e_qualified_spouse_none
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-18T19:57:36.867824+00:00
-- url     : https://prove2.me/theorems/8d2e4ffb-915c-4ef2-9f79-8f1ca3a23ac1
-- title:
--   No qualifying spouse gives zero survivor EPV
-- statement:
--   No qualifying spouse gives zero survivor EPV. A zero probability of a qualifying spouse extinguishes survivor pension liability while leaving estate guarantees unaffected. All event-year endpoints follow the contract's strict and weak inequalities. Rates and cash amounts are parameterised; this remains an open formal theorem.
--
--   The contractual and mortality relation is:
--
--   $$
--   q_i=0\ \Rightarrow\ V_R(q,\eta)=0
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
import Definitions.hex_b2.hex_7c.Def_actuarial_e_qualifiedSpouseEPV

open ActuarialDeathE

theorem actuarial_e_qualified_spouse_none (h n e r g : ℕ) (p : ℕ → ℕ → ℝ) (disc a b c increase : ℕ → ℝ) (replace : Bool) : qualifiedSpouseEPV h n e r g p (fun i => (0 : ℝ)) disc a b c increase replace = 0 := by sorry

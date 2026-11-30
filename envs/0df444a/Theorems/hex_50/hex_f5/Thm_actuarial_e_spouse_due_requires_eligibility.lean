-- Prove2me | Theorems.hex_50.hex_f5.Thm_actuarial_e_spouse_due_requires_eligibility
-- name    : actuarial_e_spouse_due_requires_eligibility
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-16T21:34:54.274568+00:00
-- url     : https://prove2.me/theorems/50f584e0-a807-4366-a6b8-e87a506dd3ea
-- title:
--   Frozen survivor entitlement
-- statement:
--   Frozen survivor entitlement. No later instalment can arise without entitlement having crystallised at death. All event-year endpoints follow the contract's strict and weak inequalities. Rates and cash amounts are parameterised; this remains an open formal theorem.
--
--   The contractual and mortality relation is:
--
--   $$
--   S(i,j,t)\bigl(1-Q(i,j)\bigr)=0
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
import Definitions.hex_71.hex_47.Def_actuarial_e_spouseEligible
import Definitions.hex_c0.hex_3d.Def_actuarial_e_spouseDue

open ActuarialDeathE

theorem actuarial_e_spouse_due_requires_eligibility (i j t : ℕ) : spouseDue i j t * (1 - spouseEligible i j) = 0 := by sorry

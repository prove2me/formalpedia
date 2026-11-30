-- Prove2me | Theorems.hex_5a.hex_96.Thm_actuarial_e_service_salary_only
-- name    : actuarial_e_service_salary_only
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-16T21:54:14.938047+00:00
-- url     : https://prove2.me/theorems/5a96691c-d126-4860-8367-c039cc1708c9
-- title:
--   Scheme-selected service benefit
-- statement:
--   Scheme-selected service benefit. Only the salary multiple is promised; the other features are contractually switched off. All event-year endpoints follow the contract's strict and weak inequalities. Rates and cash amounts are parameterised; this remains an open formal theorem.
--
--   The contractual and mortality relation is:
--
--   $$
--   L_A(t;1,0,0)=ky_t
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
import Definitions.hex_50.hex_de.Def_actuarial_e_salaryMultiple
import Definitions.hex_d7.hex_52.Def_actuarial_e_serviceBundle

open ActuarialDeathE

theorem actuarial_e_service_salary_only (k : ℝ) (salary accrued contributions : ℕ → ℝ) (t : ℕ) : serviceBundle k salary accrued contributions true false false t = salaryMultiple k salary t := by sorry

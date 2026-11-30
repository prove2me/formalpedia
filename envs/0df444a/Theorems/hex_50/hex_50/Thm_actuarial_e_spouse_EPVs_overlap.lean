-- Prove2me | Theorems.hex_50.hex_50.Thm_actuarial_e_spouse_EPVs_overlap
-- name    : actuarial_e_spouse_EPVs_overlap
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-18T08:46:43.394628+00:00
-- url     : https://prove2.me/theorems/5050deb5-c467-4738-82ab-1c8d3e37fafd
-- title:
--   Replacement survivor pension reduces EPV by overlap
-- statement:
--   Replacement survivor pension reduces EPV by overlap. The suppression difference is a calculated payment-date EPV over true joint mortality states. All event-year endpoints follow the contract's strict and weak inequalities. Rates and cash amounts are parameterised; this remains an open formal theorem.
--
--   The contractual and mortality relation is:
--
--   $$
--   V_R(0)=V_R(1)+V_O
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
import Definitions.hex_46.hex_c2.Def_actuarial_e_spouseEPV
import Definitions.hex_8b.hex_f0.Def_actuarial_e_overlapEPV

open ActuarialDeathE

theorem actuarial_e_spouse_EPVs_overlap (h n e r g : ℕ) (p : ℕ → ℕ → ℝ) (disc service defer retire base a b c increase : ℕ → ℝ) : spouseEPV h n e r g p disc a b c increase false = spouseEPV h n e r g p disc a b c increase true + overlapEPV h n r g p disc c increase := by sorry

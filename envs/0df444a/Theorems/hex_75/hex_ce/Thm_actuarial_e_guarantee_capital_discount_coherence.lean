-- Prove2me | Theorems.hex_75.hex_ce.Thm_actuarial_e_guarantee_capital_discount_coherence
-- name    : actuarial_e_guarantee_capital_discount_coherence
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-18T20:55:53.372744+00:00
-- url     : https://prove2.me/theorems/75ce50bc-cde4-4787-8e2c-26212c2f2b74
-- title:
--   Discount-coherent commuted capital exactly replaces guaranteed cashflows
-- statement:
--   Discount-coherent commuted capital exactly replaces guaranteed cashflows. A genuine forward discount identity at every actual future instalment gives equality between one death-date capital amount and separately discounted estate instalments. All event-year endpoints follow the contract's strict and weak inequalities. Rates and cash amounts are parameterised; this remains an open formal theorem.
--
--   The contractual and mortality relation is:
--
--   $$
--   v_t=v_{i+1}f_{i+1,t}\Rightarrow G_{\text{capital}}=G_{\text{stream}}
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
import Definitions.hex_f8.hex_25.Def_actuarial_e_guaranteeStreamPV
import Definitions.hex_3d.hex_54.Def_actuarial_e_guaranteeCapitalPV

open ActuarialDeathE

theorem actuarial_e_guarantee_capital_discount_coherence (n h r g i : ℕ) (disc : ℕ → ℝ) (forward : ℕ → ℕ → ℝ) (base : ℕ → ℝ) (hf : ∀ t ∈ Finset.range n, disc t = disc (i + 1) * forward (i + 1) t) : guaranteeCapitalPV n h r g i disc forward base = guaranteeStreamPV n h r g i disc base := by sorry

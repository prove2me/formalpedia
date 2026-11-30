-- Prove2me | Theorems.hex_cd.hex_29.Thm_actuarial_e_age_mixture_valid
-- name    : actuarial_e_age_mixture_valid
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-18T20:09:43.418966+00:00
-- url     : https://prove2.me/theorems/cd29915b-2245-45b8-9151-0246dee9afe9
-- title:
--   Mixed dependent-age mortality remains a valid joint law
-- statement:
--   Mixed dependent-age mortality remains a valid joint law. Nonnegative normalised scenario weights and proper scenario laws yield one proper member/dependent mortality distribution. All event-year endpoints follow the contract's strict and weak inequalities. Rates and cash amounts are parameterised; this remains an open formal theorem.
--
--   The contractual and mortality relation is:
--
--   $$
--   \sum_kw_k=1,\ p^{(k)}\ \text{valid}\ \Rightarrow\ p^{\text{mix}}\ \text{valid}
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
import Definitions.hex_fb.hex_ab.Def_actuarial_e_validLaw
import Definitions.hex_37.hex_ab.Def_actuarial_e_ageMixtureWeightsValid
import Definitions.hex_25.hex_53.Def_actuarial_e_ageMixtureLaw

open ActuarialDeathE

theorem actuarial_e_age_mixture_valid (h a : ℕ) (w : ℕ → ℝ) (laws : ℕ → ℕ → ℕ → ℝ) (hw : ageMixtureWeightsValid a w) (hp : ∀ k ∈ Finset.range a, validLaw h (laws k)) : validLaw h (ageMixtureLaw h a w laws) := by sorry

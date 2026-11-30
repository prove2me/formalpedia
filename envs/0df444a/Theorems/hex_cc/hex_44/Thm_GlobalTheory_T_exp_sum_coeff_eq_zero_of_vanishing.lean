-- Prove2me | Theorems.hex_cc.hex_44.Thm_GlobalTheory_T_exp_sum_coeff_eq_zero_of_vanishing
-- name    : GlobalTheory.T.exp_sum_coeff_eq_zero_of_vanishing
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:20:47.795152+00:00
-- url     : https://prove2.me/theorems/cc44f93b-ed8b-4ab8-8303-c8eca895beb2
-- title:
--   T: exp sum coeff eq zero of vanishing
-- statement:
--   The T construction uses the exp sum coeff eq zero of vanishing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExpSumCoeffEqZeroOfVanishingStatement.lean#L5-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExpSumCoeffEqZeroOfVanishingStatement.lean#L5-L8

import Mathlib
import Definitions.hex_cc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpSumCoeffEqZeroOfVanishing
import Mathlib
import Definitions.hex_66.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpSumCoeffEqZeroOfVanishingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exp_sum_coeff_eq_zero_of_vanishing : ∀ (N : ℕ) (Ξ : Type) (lam : Ξ → Fin N → ℝ) (c : Ξ → ℂ), Function.Injective lam → Summable c →
    (∀ t : Fin N → ℝ, ∑' ξ, c ξ * Complex.exp (2 * Real.pi * Complex.I * ∑ j, (lam ξ j : ℂ) * (t j : ℂ)) = 0) →
    ∀ ξ, c ξ = 0 := by sorry

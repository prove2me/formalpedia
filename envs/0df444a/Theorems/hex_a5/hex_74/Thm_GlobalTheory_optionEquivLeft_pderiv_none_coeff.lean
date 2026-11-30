-- Prove2me | Theorems.hex_a5.hex_74.Thm_GlobalTheory_optionEquivLeft_pderiv_none_coeff
-- name    : GlobalTheory.optionEquivLeft_pderiv_none_coeff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:45:28.49839+00:00
-- url     : https://prove2.me/theorems/a574c717-2c79-4fea-9ed2-41285eed512e
-- title:
--   Global Theory: option Equiv Left pderiv none coeff
-- statement:
--   The Global Theory construction uses the option Equiv Left pderiv none coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OptionEquivLeftPderivNoneCoeff.lean#L17-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OptionEquivLeftPderivNoneCoeff.lean#L17-L25

import Mathlib
import Definitions.hex_a4.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OptionEquivLeftPderivNoneCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open GlobalTheory

theorem GlobalTheory.optionEquivLeft_pderiv_none_coeff :
    ∀ {τ : Type} [DecidableEq τ] (k : ℕ) (s : MvPolynomial (Option τ) ℂ),
      (MvPolynomial.optionEquivLeft ℂ τ (MvPolynomial.pderiv none s)).coeff k =
        ((k : ℂ) + 1) • (MvPolynomial.optionEquivLeft ℂ τ (s)).coeff (k + 1) := by sorry

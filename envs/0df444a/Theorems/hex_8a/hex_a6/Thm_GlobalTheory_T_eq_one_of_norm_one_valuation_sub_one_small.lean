-- Prove2me | Theorems.hex_8a.hex_a6.Thm_GlobalTheory_T_eq_one_of_norm_one_valuation_sub_one_small
-- name    : GlobalTheory.T.eq_one_of_norm_one_valuation_sub_one_small
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T12:28:04.409092+00:00
-- url     : https://prove2.me/theorems/8aa6b696-0e65-5ccf-9364-4846e38fabd3
-- title:
--   T: eq one of norm one valuation sub one small
-- statement:
--   The T construction uses the eq one of norm one valuation sub one small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EqOneOfNormOneValuationSubOneSmallStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EqOneOfNormOneValuationSubOneSmallStatement.lean#L6-L7

import Mathlib
import Definitions.hex_cb.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EqOneOfNormOneValuationSubOneSmall
import Mathlib
import Definitions.hex_bb.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EqOneOfNormOneValuationSubOneSmallStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eq_one_of_norm_one_valuation_sub_one_small : ∀ (E : Type) [Field E] [NumberField E] (ε : E) (w : HeightOneSpectrum (𝓞 E)) (K : ℕ), Module.finrank ℚ E < K → (∀ v : HeightOneSpectrum (𝓞 E), v.valuation E ε ≤ 1) → (∀ φ : E →+* ℂ, ‖φ ε‖ = 1) → w.valuation E (ε - 1) ≤ WithZero.exp (-(K : ℤ)) → ε = 1 := by sorry

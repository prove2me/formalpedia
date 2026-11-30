-- Prove2me | Theorems.hex_ae.hex_3e.Thm_GlobalTheory_enorm_sub_le_lintegral_of_hasDerivAt_complex
-- name    : GlobalTheory.enorm_sub_le_lintegral_of_hasDerivAt_complex
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:20:09.381741+00:00
-- url     : https://prove2.me/theorems/ae3e4df7-2095-4487-adf0-c6b0aaa83e67
-- title:
--   Global Theory: enorm sub le lintegral of has Deriv At complex
-- statement:
--   The Global Theory construction uses the enorm sub le lintegral of has Deriv At complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasDerivAtIntegralDominatedFamily.lean#L8-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasDerivAtIntegralDominatedFamily.lean#L8-L23

import Mathlib
import Definitions.hex_a2.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDerivAtIntegralDominatedFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory
open Set Filter Topology

theorem GlobalTheory.enorm_sub_le_lintegral_of_hasDerivAt_complex (f f' : ℝ → ℂ)
    (h : ∀ s, HasDerivAt f (f' s) s) {a b : ℝ} (hab : a ≤ b) :
    ‖f b - f a‖ₑ ≤ ∫⁻ r in Ioc a b, ‖f' r‖ₑ := by sorry

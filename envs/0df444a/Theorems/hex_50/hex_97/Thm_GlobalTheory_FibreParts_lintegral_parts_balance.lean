-- Prove2me | Theorems.hex_50.hex_97.Thm_GlobalTheory_FibreParts_lintegral_parts_balance
-- name    : GlobalTheory.FibreParts.lintegral_parts_balance
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:32:39.043799+00:00
-- url     : https://prove2.me/theorems/5097f306-3583-4038-aa47-1b322b676e3f
-- title:
--   Fibre Parts: lintegral parts balance
-- statement:
--   The Fibre Parts construction uses the lintegral parts balance property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralPositiveNegativeParts.lean#L8-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralPositiveNegativeParts.lean#L8-L31

import Mathlib
import Definitions.hex_0a.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralPositiveNegativeParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
open GlobalTheory GlobalTheory.FibreParts

theorem GlobalTheory.FibreParts.lintegral_parts_balance {α : Type} [MeasurableSpace α] (μ : Measure α) (φ : α → ℝ)
    (hφ : Integrable φ μ) :
    (∫⁻ x, ENNReal.ofReal (φ x) ∂μ) + ENNReal.ofReal (-(∫ x, φ x ∂μ)) =
      (∫⁻ x, ENNReal.ofReal (-φ x) ∂μ) + ENNReal.ofReal (∫ x, φ x ∂μ) := by sorry

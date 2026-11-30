-- Prove2me | Theorems.hex_9c.hex_02.Thm_GlobalTheory_SchwartzFormIntegral_embLin_injective
-- name    : GlobalTheory.SchwartzFormIntegral.embLin_injective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:04:45.958807+00:00
-- url     : https://prove2.me/theorems/9c022032-2c99-4e7c-a260-8198beddcd4c
-- title:
--   Schwartz Form Integral: emb Lin injective
-- statement:
--   The Schwartz Form Integral construction uses the emb Lin injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzIntegralEqOfBounds.lean#L74-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzIntegralEqOfBounds.lean#L74-L80

import Mathlib
import Definitions.hex_be.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzIntegralEqOfBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.SchwartzFormIntegral
open scoped BoundedContinuousFunction
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem GlobalTheory.SchwartzFormIntegral.embLin_injective (N : ℕ) : Function.Injective (embLin (D := D) N) := by sorry

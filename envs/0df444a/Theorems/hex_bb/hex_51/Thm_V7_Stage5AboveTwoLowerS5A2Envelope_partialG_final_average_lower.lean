-- Prove2me | Theorems.hex_bb.hex_51.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_partialG_final_average_lower
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.partialG_final_average_lower
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:14:30.109793+00:00
-- url     : https://prove2.me/theorems/bb51f6ad-39f5-4498-9317-782f94e50d4a
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: partial G final average lower
-- statement:
--   The Stage5 Above Two Lower S5 A2 Envelope construction uses the partial G final average lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/OptimizerRadius.lean#L166-L215
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/OptimizerRadius.lean#L166-L215

import Definitions.hex_a1.hex_20.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_BaseGradient
import Definitions.hex_e5.hex_48.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OptimizerRadius
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair

theorem V7.Stage5AboveTwoLowerS5A2Envelope.partialG_final_average_lower (data : LowerCompletionData p d T)
    (hp : 1 < p) (hT : 1 ≤ T)
    (hDelta : data.Delta = (T : ℝ) ^ (-1 / p))
    (hsteps : ∀ t < T,
      (∀ s < t, data.sigma s ≠ data.sigma t) ∧
      (data.xi t = 1 ∨ data.xi t = -1) ∧
      ResistingMaximumAt data t) (x : Point d) :
    -data.Delta * lpNorm p x - (T - 1 : ℕ) * data.delta / 2 ≤
      data.partialG (T - 1) x := by sorry

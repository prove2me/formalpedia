-- Prove2me | Theorems.hex_9c.hex_55.Thm_GlobalTheory_OriginBox_stepPt_var
-- name    : GlobalTheory.OriginBox.stepPt_var
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T19:02:35.481779+00:00
-- url     : https://prove2.me/theorems/9c5581c5-a7a3-58d8-a6b0-755cc5e7a85b
-- title:
--   Origin Box: step Pt var
-- statement:
--   The Origin Box construction uses the step Pt var property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldingCharacterPhaseOriginValuationLeBox.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldingCharacterPhaseOriginValuationLeBox.lean#L11-L13

import Mathlib
import Definitions.hex_8c.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AuxiliaryVectorUniformizerExponent
import Definitions.hex_5d.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingCharacterPhaseOriginValuationLeBox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix
open GlobalTheory.OriginBox GlobalTheory.FunObj GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.RootEx
open GlobalTheory GlobalTheory.OriginBox
variable {k : Type} [Field k] {n n' : Type} {c : ℕ}

theorem GlobalTheory.OriginBox.stepPt_var (x₀ : Matrix n n' k) (e : StepVar n c n' → k) {r : n ⊕ Fin c} {s : n' ⊕ Fin (c + 1)}
    (h : Free (c / 2 + 1) (r, s) ∨ Kept (r, s)) (hb : basePt c x₀ r s = 0) : stepPt x₀ e r s = e ⟨(r, s), h⟩ := by sorry

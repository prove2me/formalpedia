-- Prove2me | Theorems.hex_4b.hex_ae.Thm_GlobalTheory_OriginBox_basePt_inl_inr
-- name    : GlobalTheory.OriginBox.basePt_inl_inr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T19:04:12.554999+00:00
-- url     : https://prove2.me/theorems/4bae1c19-1ae5-5377-998f-627195334f00
-- title:
--   Origin Box: base Pt inl inr
-- statement:
--   The Origin Box construction uses the base Pt inl inr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldingCharacterPhaseOriginValuationLeBox.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldingCharacterPhaseOriginValuationLeBox.lean#L18-L19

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

theorem GlobalTheory.OriginBox.basePt_inl_inr (x₀ : Matrix n n' k) (r : n) (i : Fin (c + 1)) : basePt c x₀ (.inl r) (.inr i) = 0 := by sorry

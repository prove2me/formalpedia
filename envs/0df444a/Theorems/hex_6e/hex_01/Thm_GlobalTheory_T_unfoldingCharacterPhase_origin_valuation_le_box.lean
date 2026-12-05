-- Prove2me | Theorems.hex_6e.hex_01.Thm_GlobalTheory_T_unfoldingCharacterPhase_origin_valuation_le_box
-- name    : GlobalTheory.T.unfoldingCharacterPhase_origin_valuation_le_box
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T19:24:57.865539+00:00
-- url     : https://prove2.me/theorems/6e01d62a-ad4f-568c-a33a-b0f14ac15588
-- title:
--   T: unfolding Character Phase origin valuation le box
-- statement:
--   The T construction uses the unfolding Character Phase origin valuation le box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldingCharacterPhaseOriginValuationLeBoxStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldingCharacterPhaseOriginValuationLeBoxStatement.lean#L8-L9

import Mathlib
import Definitions.hex_5d.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingCharacterPhaseOriginValuationLeBox
import Mathlib
import Definitions.hex_8c.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AuxiliaryVectorUniformizerExponent
import Definitions.hex_c7.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingCharacterPhaseOriginValuationLeBoxStatement
import Theorems.hex_c4.hex_08.Thm_GlobalTheory_Segre_Embeds_box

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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unfoldingCharacterPhase_origin_valuation_le_box : ∀ {k : Type} [Field k] [ValuativeRel k] (G : Grid k) (ϖ : kˣ) (a a' : ℤ) (e : Vars G), e ∈ box G ϖ a a' → valuation k (phase (0 : ColArgs G) e) ≤ valuation k ((ϖ ^ (a + a') : kˣ) : k) := by sorry

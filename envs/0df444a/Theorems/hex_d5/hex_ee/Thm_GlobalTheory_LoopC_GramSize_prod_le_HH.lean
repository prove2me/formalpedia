-- Prove2me | Theorems.hex_d5.hex_ee.Thm_GlobalTheory_LoopC_GramSize_prod_le_HH
-- name    : GlobalTheory.LoopC.GramSize.prod_le_HH
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:45:34.166284+00:00
-- url     : https://prove2.me/theorems/d5ee1a3f-a6c9-50ee-b911-7940fd61da83
-- title:
--   Gram Size: prod le HH
-- statement:
--   The Gram Size construction uses the prod le HH property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsGramRepresentativeSizeLeHHSq.lean#L354-L380
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsGramRepresentativeSizeLeHHSq.lean#L354-L380

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
import Definitions.hex_c0.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsGramRepresentativeSizeLeHHSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.GramSize

theorem GlobalTheory.LoopC.GramSize.prod_le_HH (D : D7) (b C x : ℝ) (hb : 1 ≤ b) (Z : GramM D) (hx : x ≤ 2 * C ^ 2 * (D.R.m : ℝ) ^ 3)
    (X : D.what₂.Tau → ℝ) (h0 : ∀ τ, 0 ≤ X τ) (h : ∀ τ, X τ ≤ b ^ x * locSize D b C Z τ ^ 2) :
    ∏ τ, X τ ≤ HHZ D b C Z ^ 2 := by sorry

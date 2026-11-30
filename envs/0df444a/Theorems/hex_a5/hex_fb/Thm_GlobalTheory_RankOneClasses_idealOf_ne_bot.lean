-- Prove2me | Theorems.hex_a5.hex_fb.Thm_GlobalTheory_RankOneClasses_idealOf_ne_bot
-- name    : GlobalTheory.RankOneClasses.idealOf_ne_bot
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:36:21.990275+00:00
-- url     : https://prove2.me/theorems/a5fbf25f-2343-4d78-a2e1-34774c4f1280
-- title:
--   Rank One Classes: ideal Of ne bot
-- statement:
--   The Rank One Classes construction uses the ideal Of ne bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardRankOneHermitianLatticeClassesLe.lean#L73-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardRankOneHermitianLatticeClassesLe.lean#L73-L77

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_96.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardRankOneHermitianLatticeClassesLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.RankOneClasses
open scoped nonZeroDivisors
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem GlobalTheory.RankOneClasses.idealOf_ne_bot {β : E} (hβ : β ≠ 0) {L : Submodule (𝓞 E) E}
    (h : Submodule.IsLattice E L) : idealOf β L ≠ ⊥ := by sorry

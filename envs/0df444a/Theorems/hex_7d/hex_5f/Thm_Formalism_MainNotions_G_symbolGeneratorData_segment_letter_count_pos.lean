-- Prove2me | Theorems.hex_7d.hex_5f.Thm_Formalism_MainNotions_G_symbolGeneratorData_segment_letter_count_pos
-- name    : Formalism.MainNotions.G.symbolGeneratorData.segment_letter_count_pos
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:57:21.066379+00:00
-- url     : https://prove2.me/theorems/7d5fd58d-6399-53f0-9359-abd05c258d33
-- title:
--   symbol Generator Data: segment letter count pos
-- statement:
--   The symbol Generator Data construction uses the segment letter count pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/LetterWeightPos.lean#L256-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/LetterWeightPos.lean#L256-L265

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_b0.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_LetterWeightPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {p n' r K : ℕ} [Fact p.Prime] [NeZero n'] [NeZero r] [NeZero K] {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra (WF p n') O] (Cx : Ctx p n' r K O) (j : ℤ)

theorem Formalism.MainNotions.G.symbolGeneratorData.segment_letter_count_pos : 0 < Mj Cx.Fr j := by sorry

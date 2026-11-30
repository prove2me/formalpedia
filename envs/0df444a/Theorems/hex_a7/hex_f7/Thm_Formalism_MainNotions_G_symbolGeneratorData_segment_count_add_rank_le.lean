-- Prove2me | Theorems.hex_a7.hex_f7.Thm_Formalism_MainNotions_G_symbolGeneratorData_segment_count_add_rank_le
-- name    : Formalism.MainNotions.G.symbolGeneratorData.segment_count_add_rank_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:38:13.595626+00:00
-- url     : https://prove2.me/theorems/a7f71a1f-53e6-534a-94ec-af8b29ca6474
-- title:
--   symbol Generator Data: segment count add rank le
-- statement:
--   The symbol Generator Data construction uses the segment count add rank le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/LetterWeightPos.lean#L267-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/LetterWeightPos.lean#L267-L271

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

theorem Formalism.MainNotions.G.symbolGeneratorData.segment_count_add_rank_le : Mj Cx.Fr j + r ≤ K := by sorry

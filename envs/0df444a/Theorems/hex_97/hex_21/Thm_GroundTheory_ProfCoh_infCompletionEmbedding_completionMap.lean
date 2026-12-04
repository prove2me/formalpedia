-- Prove2me | Theorems.hex_97.hex_21.Thm_GroundTheory_ProfCoh_infCompletionEmbedding_completionMap
-- name    : GroundTheory.ProfCoh.infCompletionEmbedding_completionMap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:42:23.526478+00:00
-- url     : https://prove2.me/theorems/9721f5de-57e8-5071-9b31-8f05a4eca407
-- title:
--   Prof Coh: inf Completion Embedding completion Map
-- statement:
--   The Prof Coh construction uses the inf Completion Embedding completion Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalLimits/InfLiesOver.lean#L84-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalLimits/InfLiesOver.lean#L84-L93

import Mathlib
import Definitions.hex_84.hex_48.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_InfDefs
import Definitions.hex_a9.hex_bb.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_LiesOver
import Definitions.hex_dc.hex_07.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_InfLiesOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField GroundTheory.Global FiniteSubfield NumberField.InfinitePlace.Completion
open scoped NumberField.LiesOver
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable {K : FiniteSubfield} {v : NumberField.InfinitePlace K.1}
  (ι : ℚ̄ →ₐ[K.1] AlgebraicClosure v.Completion)
  {F E : FiniteSubfield} [Fact (K ≤ F)] [Fact (K ≤ E)] [Fact (F ≤ E)]

theorem GroundTheory.ProfCoh.infCompletionEmbedding_completionMap
    (a : (infPlaceOfEmbedding ι F : NumberField.InfinitePlace F.1).Completion) :
    infCompletionEmbedding ι E (NumberField.LiesOver.completionMap
      (v := (infPlaceOfEmbedding ι F : NumberField.InfinitePlace F.1))
      (w := (infPlaceOfEmbedding ι E : NumberField.InfinitePlace E.1)) a) =
      infCompletionEmbedding ι F a := by sorry

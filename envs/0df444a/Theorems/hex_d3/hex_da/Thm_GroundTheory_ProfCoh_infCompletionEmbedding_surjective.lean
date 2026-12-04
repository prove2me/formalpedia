-- Prove2me | Theorems.hex_d3.hex_da.Thm_GroundTheory_ProfCoh_infCompletionEmbedding_surjective
-- name    : GroundTheory.ProfCoh.infCompletionEmbedding_surjective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:42:31.631483+00:00
-- url     : https://prove2.me/theorems/d3daef9d-a41f-5301-8848-42499ed88576
-- title:
--   Prof Coh: inf Completion Embedding surjective
-- statement:
--   The Prof Coh construction uses the inf Completion Embedding surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalLimits/InfRange.lean#L67-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalLimits/InfRange.lean#L67-L79

import Mathlib
import Definitions.hex_dc.hex_07.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_InfLiesOver
import Definitions.hex_de.hex_e2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_ApplyCompletionEmbeddingOfLocalDecompHomEqOne
import Definitions.hex_bb.hex_1e.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_InfRange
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
open NumberField GroundTheory.Global FiniteSubfield
open scoped NumberField.LiesOver
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable {K : FiniteSubfield} {v : NumberField.InfinitePlace K.1}
  (ι : ℚ̄ →ₐ[K.1] AlgebraicClosure v.Completion)
variable (F : FiniteSubfield) [Fact (K ≤ F)] [F.1.fixingSubgroup.Normal]
omit [F.1.fixingSubgroup.Normal]

theorem GroundTheory.ProfCoh.infCompletionEmbedding_surjective {r : F.1} (hr : r ^ 2 = -1) :
    Function.Surjective (infCompletionEmbedding ι F) := by sorry

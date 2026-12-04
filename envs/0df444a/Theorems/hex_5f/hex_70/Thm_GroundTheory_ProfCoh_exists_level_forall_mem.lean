-- Prove2me | Theorems.hex_5f.hex_70.Thm_GroundTheory_ProfCoh_exists_level_forall_mem
-- name    : GroundTheory.ProfCoh.exists_level_forall_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:00:03.600776+00:00
-- url     : https://prove2.me/theorems/5f700f50-b23c-54f0-840a-454b1c1e7cec
-- title:
--   Prof Coh: exists level forall mem
-- statement:
--   The Prof Coh construction uses the exists level forall mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalLimits/ApplyCompletionEmbeddingOfLocalDecompHomEqOne.lean#L239-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalLimits/ApplyCompletionEmbeddingOfLocalDecompHomEqOne.lean#L239-L248

import Mathlib
import Definitions.hex_a9.hex_bb.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_LiesOver
import Definitions.hex_24.hex_45.Def_GroundTheory_LocalFields_ExtensionsOfDegree
import Definitions.hex_de.hex_e2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_ApplyCompletionEmbeddingOfLocalDecompHomEqOne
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
open Polynomial IsDedekindDomain NumberField IntermediateField GroundTheory.Global GroundTheory.Global.SemiLocal
  FiniteSubfield
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable {K : FiniteSubfield} {v : HeightOneSpectrum (𝓞 K.1)}
  (ι : ℚ̄ →ₐ[K.1] AlgebraicClosure (v.adicCompletion K.1))
attribute [local instance] nontriviallyNormedFieldAdicCompletion

theorem GroundTheory.ProfCoh.exists_level_forall_mem (S : Finset (AlgebraicClosure (v.adicCompletion K.1))) :
    ∃ p : GLevel K, ∀ α ∈ S, ∃ y : (placeOfEmbedding ι p.1).1.adicCompletion p.1.1,
      completionEmbedding ι p.1 y = α := by sorry

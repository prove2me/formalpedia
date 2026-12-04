-- Prove2me | Theorems.hex_c5.hex_4b.Thm_GroundTheory_ProfCoh_exists_level_completionEmbedding_eq
-- name    : GroundTheory.ProfCoh.exists_level_completionEmbedding_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:42:40.893832+00:00
-- url     : https://prove2.me/theorems/c54bbdbd-1e54-541d-b2ba-cb887fd4b4ed
-- title:
--   Prof Coh: exists level completion Embedding eq
-- statement:
--   The Prof Coh construction uses the exists level completion Embedding eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalLimits/ApplyCompletionEmbeddingOfLocalDecompHomEqOne.lean#L192-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalLimits/ApplyCompletionEmbeddingOfLocalDecompHomEqOne.lean#L192-L230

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

theorem GroundTheory.ProfCoh.exists_level_completionEmbedding_eq (α : AlgebraicClosure (v.adicCompletion K.1)) :
    ∃ (p : GLevel K) (y : (placeOfEmbedding ι p.1).1.adicCompletion p.1.1),
      completionEmbedding ι p.1 y = α := by sorry

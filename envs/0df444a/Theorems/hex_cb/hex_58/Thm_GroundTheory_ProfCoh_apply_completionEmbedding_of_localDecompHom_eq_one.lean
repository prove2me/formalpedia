-- Prove2me | Theorems.hex_cb.hex_58.Thm_GroundTheory_ProfCoh_apply_completionEmbedding_of_localDecompHom_eq_one
-- name    : GroundTheory.ProfCoh.apply_completionEmbedding_of_localDecompHom_eq_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:56:57.182483+00:00
-- url     : https://prove2.me/theorems/cb58b4cc-468a-5443-978b-bc667015fbec
-- title:
--   Prof Coh: apply completion Embedding of local Decomp Hom eq one
-- statement:
--   The Prof Coh construction uses the apply completion Embedding of local Decomp Hom eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalLimits/ApplyCompletionEmbeddingOfLocalDecompHomEqOne.lean#L266-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalLimits/ApplyCompletionEmbeddingOfLocalDecompHomEqOne.lean#L266-L277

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

theorem GroundTheory.ProfCoh.apply_completionEmbedding_of_localDecompHom_eq_one (F : FiniteSubfield) [Fact (K ≤ F)]
    [F.1.fixingSubgroup.Normal]
    {σ : Gal(AlgebraicClosure (v.adicCompletion K.1)/v.adicCompletion K.1)}
    (hσ : localDecompHom ι F σ = 1) (y : (placeOfEmbedding ι F).1.adicCompletion F.1) :
    σ (completionEmbedding ι F y) = completionEmbedding ι F y := by sorry

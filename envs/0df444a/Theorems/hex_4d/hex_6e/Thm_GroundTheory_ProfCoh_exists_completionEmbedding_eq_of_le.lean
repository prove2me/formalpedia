-- Prove2me | Theorems.hex_4d.hex_6e.Thm_GroundTheory_ProfCoh_exists_completionEmbedding_eq_of_le
-- name    : GroundTheory.ProfCoh.exists_completionEmbedding_eq_of_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:59:40.505115+00:00
-- url     : https://prove2.me/theorems/4d6ed08d-1d0c-5885-9dc0-c2e376ce74f3
-- title:
--   Prof Coh: exists completion Embedding eq of le
-- statement:
--   The Prof Coh construction uses the exists completion Embedding eq of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalLimits/ApplyCompletionEmbeddingOfLocalDecompHomEqOne.lean#L232-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalLimits/ApplyCompletionEmbeddingOfLocalDecompHomEqOne.lean#L232-L237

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

theorem GroundTheory.ProfCoh.exists_completionEmbedding_eq_of_le {p q : GLevel K} (h : p ≤ q)
    (y : (placeOfEmbedding ι p.1).1.adicCompletion p.1.1) :
    ∃ z : (placeOfEmbedding ι q.1).1.adicCompletion q.1.1,
      completionEmbedding ι q.1 z = completionEmbedding ι p.1 y := by sorry

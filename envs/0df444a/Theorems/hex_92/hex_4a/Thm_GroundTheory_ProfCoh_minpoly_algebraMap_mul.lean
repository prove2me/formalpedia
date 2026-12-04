-- Prove2me | Theorems.hex_92.hex_4a.Thm_GroundTheory_ProfCoh_minpoly_algebraMap_mul
-- name    : GroundTheory.ProfCoh.minpoly_algebraMap_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:42:45.512599+00:00
-- url     : https://prove2.me/theorems/924a61ad-32e4-5596-bd84-669c9ba577ee
-- title:
--   Prof Coh: minpoly algebra Map mul
-- statement:
--   The Prof Coh construction uses the minpoly algebra Map mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalLimits/ApplyCompletionEmbeddingOfLocalDecompHomEqOne.lean#L159-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalLimits/ApplyCompletionEmbeddingOfLocalDecompHomEqOne.lean#L159-L175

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

theorem GroundTheory.ProfCoh.minpoly_algebraMap_mul {c : v.adicCompletion K.1} (hc : c ≠ 0)
    (α : AlgebraicClosure (v.adicCompletion K.1)) :
    minpoly (v.adicCompletion K.1) (algebraMap _ _ c * α) =
      scaleRoots (minpoly (v.adicCompletion K.1) α) c := by sorry

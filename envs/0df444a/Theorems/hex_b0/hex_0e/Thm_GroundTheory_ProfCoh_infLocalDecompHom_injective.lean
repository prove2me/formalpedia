-- Prove2me | Theorems.hex_b0.hex_0e.Thm_GroundTheory_ProfCoh_infLocalDecompHom_injective
-- name    : GroundTheory.ProfCoh.infLocalDecompHom_injective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:42:36.702183+00:00
-- url     : https://prove2.me/theorems/b00ee1f8-b054-5be1-afbb-970a83b81327
-- title:
--   Prof Coh: inf Local Decomp Hom injective
-- statement:
--   The Prof Coh construction uses the inf Local Decomp Hom injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalLimits/InfRange.lean#L81-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalLimits/InfRange.lean#L81-L93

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

theorem GroundTheory.ProfCoh.infLocalDecompHom_injective (hF : Function.Surjective (infCompletionEmbedding ι F)) :
    Function.Injective (infLocalDecompHom ι F) := by sorry

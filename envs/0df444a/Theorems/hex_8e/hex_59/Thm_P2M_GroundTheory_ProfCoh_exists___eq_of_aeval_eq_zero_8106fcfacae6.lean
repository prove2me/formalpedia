-- Prove2me | Theorems.hex_8e.hex_59.Thm_P2M_GroundTheory_ProfCoh_exists___eq_of_aeval_eq_zero_8106fcfacae6
-- name    : P2M_GroundTheory_ProfCoh_exists___eq_of_aeval_eq_zero_8106fcfacae6
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:43:00.335857+00:00
-- url     : https://prove2.me/theorems/8e59c6f8-43b2-5b6c-b8db-7082a50dc4a1
-- title:
--   P2 M Ground Theory Prof Coh exists   eq of aeval eq zero 8106fcfacae6: P2 M Ground Theory Prof Coh exists   eq of aeval eq zero 8106fcfacae6
-- statement:
--   The P2 M Ground Theory Prof Coh exists   eq of aeval eq zero 8106fcfacae6 construction uses the P2 M Ground Theory Prof Coh exists   eq of aeval eq zero 8106fcfacae6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalLimits/ApplyCompletionEmbeddingOfLocalDecompHomEqOne.lean#L177-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalLimits/ApplyCompletionEmbeddingOfLocalDecompHomEqOne.lean#L177-L185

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

theorem P2M_GroundTheory_ProfCoh_exists___eq_of_aeval_eq_zero_8106fcfacae6 {g : K.1[X]} (hg : g ≠ 0)
    {β : AlgebraicClosure (v.adicCompletion K.1)} (hβ : aeval β g = 0) : ∃ r : ℚ̄, ι r = β := by sorry

alias «GroundTheory».«ProfCoh».«exists_ι_eq_of_aeval_eq_zero» := P2M_GroundTheory_ProfCoh_exists___eq_of_aeval_eq_zero_8106fcfacae6

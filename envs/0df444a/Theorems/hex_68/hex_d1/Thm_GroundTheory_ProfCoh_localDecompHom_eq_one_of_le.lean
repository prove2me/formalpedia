-- Prove2me | Theorems.hex_68.hex_d1.Thm_GroundTheory_ProfCoh_localDecompHom_eq_one_of_le
-- name    : GroundTheory.ProfCoh.localDecompHom_eq_one_of_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:43:11.660475+00:00
-- url     : https://prove2.me/theorems/68d1419a-c5d2-5d86-b7b0-14856d57cf64
-- title:
--   Prof Coh: local Decomp Hom eq one of le
-- statement:
--   The Prof Coh construction uses the local Decomp Hom eq one of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalLimits/Colimit.lean#L57-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalLimits/Colimit.lean#L57-L69

import Mathlib
import Definitions.hex_de.hex_e2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_ApplyCompletionEmbeddingOfLocalDecompHomEqOne
import Definitions.hex_43.hex_74.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_LocalTransition
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_f9.hex_c9.Def_GroundTheory_ProfiniteCohomology_Factor
import Definitions.hex_48.hex_11.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_Colimit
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
open CategoryTheory IsDedekindDomain NumberField IntermediateField GroundTheory.Global
  GroundTheory.Global.SemiLocal FiniteSubfield
open scoped Pointwise
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable {K : FiniteSubfield} {v : HeightOneSpectrum (𝓞 K.1)}
  (ι : ℚ̄ →ₐ[K.1] AlgebraicClosure (v.adicCompletion K.1))

theorem GroundTheory.ProfCoh.localDecompHom_eq_one_of_le {F E : FiniteSubfield} [Fact (K ≤ F)] [Fact (K ≤ E)]
    [F.1.fixingSubgroup.Normal] [E.1.fixingSubgroup.Normal] (h : F.1 ≤ E.1)
    {σ : Gal(AlgebraicClosure (v.adicCompletion K.1)/v.adicCompletion K.1)}
    (hσ : localDecompHom ι E σ = 1) : localDecompHom ι F σ = 1 := by sorry

-- Prove2me | Theorems.hex_a8.hex_0b.Thm_GroundTheory_ProfCoh_gsRes_gsRes
-- name    : GroundTheory.ProfCoh.gsRes_gsRes
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T09:42:25.238155+00:00
-- url     : https://prove2.me/theorems/a80b6621-2882-5bdd-8ca3-36c403a75777
-- title:
--   Prof Coh: gs Res gs Res
-- statement:
--   The Prof Coh construction uses the gs Res gs Res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoitouTate/PoitouTateInfinite/Restrict.lean#L72-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoitouTate/PoitouTateInfinite/Restrict.lean#L72-L77

import Mathlib
import Definitions.hex_98.hex_87.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_LocalMaps
import Definitions.hex_d1.hex_6a.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_IsUnramifiedOutsideIffLeMaxUnramifiedOutside
import Definitions.hex_90.hex_a4.Def_GroundTheory_ProfiniteCohomology_PoitouTate_PoitouTateInfinite_Restrict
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
open NumberField IsDedekindDomain
noncomputable section
universe u
variable {K Ω : Type u} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
  {S T U : Set (HeightOneSpectrum (𝓞 K))}

theorem GroundTheory.ProfCoh.gsRes_gsRes (hTS : T ⊆ S) (hUT : U ⊆ T) (σ : galUnramifiedOutside K Ω S) :
    gsRes hUT (gsRes hTS σ) = gsRes (hUT.trans hTS) σ := by sorry

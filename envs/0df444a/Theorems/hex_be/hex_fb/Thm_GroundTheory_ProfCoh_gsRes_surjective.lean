-- Prove2me | Theorems.hex_be.hex_fb.Thm_GroundTheory_ProfCoh_gsRes_surjective
-- name    : GroundTheory.ProfCoh.gsRes_surjective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T09:42:27.382578+00:00
-- url     : https://prove2.me/theorems/befb53f0-2798-53bd-807a-3df966d20a77
-- title:
--   Prof Coh: gs Res surjective
-- statement:
--   The Prof Coh construction uses the gs Res surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoitouTate/PoitouTateInfinite/Restrict.lean#L67-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoitouTate/PoitouTateInfinite/Restrict.lean#L67-L70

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

theorem GroundTheory.ProfCoh.gsRes_surjective (h : T ⊆ S) : Function.Surjective (gsRes (Ω := Ω) h) := by sorry

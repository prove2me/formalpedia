-- Prove2me | Theorems.hex_94.hex_f6.Thm_GroundTheory_ProfCoh_sUnitsKummerSequence_shortExact
-- name    : GroundTheory.ProfCoh.sUnitsKummerSequence_shortExact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:04:01.049373+00:00
-- url     : https://prove2.me/theorems/94f6ea42-08cc-5622-871a-e638a0fe9d41
-- title:
--   Prof Coh: s Units Kummer Sequence short Exact
-- statement:
--   The Prof Coh construction uses the s Units Kummer Sequence short Exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/SUnits.lean#L388-L417
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/SUnits.lean#L388-L417

import Mathlib
import Definitions.hex_f1.hex_db.Def_GroundTheory_GlobalFields_SUnits
import Definitions.hex_c5.hex_72.Def_GroundTheory_GlobalFields_KummerTheory_Unramified
import Definitions.hex_d1.hex_6a.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_IsUnramifiedOutsideIffLeMaxUnramifiedOutside
import Definitions.hex_d1.hex_84.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SUnitsDefs
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_01.hex_56.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SUnits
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
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum CategoryTheory
universe u
variable {F : Type u} [Field F] [NumberField F] {Ω : Type u} [Field Ω] [Algebra F Ω]
variable (S : Set (HeightOneSpectrum (𝓞 F)))
variable [IsGalois F Ω]
variable [IsSepClosed Ω]

theorem GroundTheory.ProfCoh.sUnitsKummerSequence_shortExact (n : ℕ) [NeZero n]
    (hnS : ∀ v ∉ S, ((n : ℕ) : 𝓞 F) ∉ v.asIdeal) :
    (sUnitsKummerSequence S (maxUnramifiedOutside F Ω S) n).ShortExact := by sorry

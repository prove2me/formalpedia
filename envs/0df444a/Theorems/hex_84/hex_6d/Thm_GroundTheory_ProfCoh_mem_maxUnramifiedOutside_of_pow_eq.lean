-- Prove2me | Theorems.hex_84.hex_6d.Thm_GroundTheory_ProfCoh_mem_maxUnramifiedOutside_of_pow_eq
-- name    : GroundTheory.ProfCoh.mem_maxUnramifiedOutside_of_pow_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:37:25.669847+00:00
-- url     : https://prove2.me/theorems/846dfc9a-af03-5883-b4b1-e06de87ffb93
-- title:
--   Prof Coh: mem max Unramified Outside of pow eq
-- statement:
--   The Prof Coh construction uses the mem max Unramified Outside of pow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/SUnits.lean#L318-L352
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/SUnits.lean#L318-L352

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

theorem GroundTheory.ProfCoh.mem_maxUnramifiedOutside_of_pow_eq {n : ℕ} (hn : n ≠ 0)
    (hnS : ∀ v ∉ S, ((n : ℕ) : 𝓞 F) ∉ v.asIdeal) {y : (maxUnramifiedOutside F Ω S)ˣ}
    (hy : y ∈ sUnitsMax F Ω S) {α : Ω} (hα : α ^ n = ((y : maxUnramifiedOutside F Ω S) : Ω)) :
    α ∈ maxUnramifiedOutside F Ω S := by sorry

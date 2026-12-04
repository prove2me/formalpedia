-- Prove2me | Theorems.hex_b4.hex_64.Thm_GroundTheory_ProfCoh_mem_sUnitsOf_of_pow_mem
-- name    : GroundTheory.ProfCoh.mem_sUnitsOf_of_pow_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:42:24.887623+00:00
-- url     : https://prove2.me/theorems/b4647ef6-f075-5107-8341-8ddc89e2878f
-- title:
--   Prof Coh: mem s Units Of of pow mem
-- statement:
--   The Prof Coh construction uses the mem s Units Of of pow mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/SUnits.lean#L359-L365
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/SUnits.lean#L359-L365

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

theorem GroundTheory.ProfCoh.mem_sUnitsOf_of_pow_mem (E : Type u) [Field E] [Algebra F E] {n : ℕ} (hn : n ≠ 0)
    {β : Eˣ} (hβ : β ^ n ∈ sUnitsOf S E) : β ∈ sUnitsOf S E := by sorry

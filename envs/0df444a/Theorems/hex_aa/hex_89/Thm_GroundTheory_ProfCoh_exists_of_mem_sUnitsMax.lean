-- Prove2me | Theorems.hex_aa.hex_89.Thm_GroundTheory_ProfCoh_exists_of_mem_sUnitsMax
-- name    : GroundTheory.ProfCoh.exists_of_mem_sUnitsMax
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:37:52.59089+00:00
-- url     : https://prove2.me/theorems/aa893241-cd4a-5cc0-aeaf-c6c675ba3d45
-- title:
--   Prof Coh: exists of mem s Units Max
-- statement:
--   The Prof Coh construction uses the exists of mem s Units Max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/SUnits.lean#L282-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/SUnits.lean#L282-L300

import Mathlib
import Definitions.hex_f1.hex_db.Def_GroundTheory_GlobalFields_SUnits
import Definitions.hex_c5.hex_72.Def_GroundTheory_GlobalFields_KummerTheory_Unramified
import Definitions.hex_d1.hex_6a.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_IsUnramifiedOutsideIffLeMaxUnramifiedOutside
import Definitions.hex_d1.hex_84.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SUnitsDefs
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_01.hex_56.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SUnits
import Theorems.hex_ac.hex_43.Thm_GroundTheory_ProfCoh_IsUnramifiedOutside_map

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
variable (F : Type u) [Field F] [NumberField F] (Ω : Type u) [Field Ω] [Algebra F Ω]
variable (S : Set (HeightOneSpectrum (𝓞 F)))
variable [IsGalois F Ω]

theorem GroundTheory.ProfCoh.exists_of_mem_sUnitsMax {y : (maxUnramifiedOutside F Ω S)ˣ}
    (hy : y ∈ sUnitsMax F Ω S) :
    ∃ (L : IntermediateField F Ω) (_ : FiniteDimensional F L)
      (hL : L ≤ maxUnramifiedOutside F Ω S) (x : Lˣ), x ∈ sUnitsOf S L ∧
        Units.map (IntermediateField.inclusion hL : L →* maxUnramifiedOutside F Ω S) x = y := by sorry

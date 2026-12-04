-- Prove2me | Theorems.hex_a5.hex_07.Thm_GroundTheory_ProfCoh_map_inclusion_mem_sUnitsMax_iff
-- name    : GroundTheory.ProfCoh.map_inclusion_mem_sUnitsMax_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:00:29.938653+00:00
-- url     : https://prove2.me/theorems/a5071601-acb4-520b-9cec-e82c965c5e26
-- title:
--   Prof Coh: map inclusion mem s Units Max iff
-- statement:
--   The Prof Coh construction uses the map inclusion mem s Units Max iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/SUnits.lean#L264-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/SUnits.lean#L264-L278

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

theorem GroundTheory.ProfCoh.map_inclusion_mem_sUnitsMax_iff {L : IntermediateField F Ω}
    (hL : L ≤ maxUnramifiedOutside F Ω S) {x : Lˣ} :
    Units.map (IntermediateField.inclusion hL : L →* maxUnramifiedOutside F Ω S) x ∈
      sUnitsMax F Ω S ↔ x ∈ sUnitsOf S L := by sorry

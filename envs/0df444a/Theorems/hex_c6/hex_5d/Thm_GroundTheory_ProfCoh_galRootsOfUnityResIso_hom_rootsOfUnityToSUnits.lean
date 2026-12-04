-- Prove2me | Theorems.hex_c6.hex_5d.Thm_GroundTheory_ProfCoh_galRootsOfUnityResIso_hom_rootsOfUnityToSUnits
-- name    : GroundTheory.ProfCoh.galRootsOfUnityResIso_hom_rootsOfUnityToSUnits
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:26:27.195153+00:00
-- url     : https://prove2.me/theorems/c65d6902-075b-56bf-9988-3cc392cdb089
-- title:
--   Prof Coh: gal Roots Of Unity Res Iso hom roots Of Unity To SUnits
-- statement:
--   The Prof Coh construction uses the gal Roots Of Unity Res Iso hom roots Of Unity To SUnits property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseChangeModules.lean#L143-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseChangeModules.lean#L143-L150

import Mathlib
import Definitions.hex_53.hex_a7.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseChangeDefs
import Definitions.hex_19.hex_73.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SInvariantToInvariantsEqZeroIff
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
import Definitions.hex_96.hex_ef.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseChangeModules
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
open NumberField IsDedekindDomain CategoryTheory
universe u
noncomputable section
variable {F L Ω : Type u} [Field F] [Field L] [Field Ω] [Algebra F L] [Algebra F Ω] [Algebra L Ω]
  [IsScalarTower F L Ω] {E : IntermediateField F Ω} {E' : IntermediateField L Ω}
  (h : E'.restrictScalars F = E)
variable [NumberField F] [NumberField L] (S : Set (HeightOneSpectrum (𝓞 F)))

theorem GroundTheory.ProfCoh.galRootsOfUnityResIso_hom_rootsOfUnityToSUnits (n : ℕ) [NeZero n] :
    (galRootsOfUnityResIso h n).hom ≫ (Rep.resFunctor _).map (rootsOfUnityToSUnits (placesOver S : Set (HeightOneSpectrum (𝓞 L))) E' n) =
      (Rep.resFunctor _).map (rootsOfUnityToSUnits S E n) ≫ (galSUnitsResIso h S).hom := by sorry

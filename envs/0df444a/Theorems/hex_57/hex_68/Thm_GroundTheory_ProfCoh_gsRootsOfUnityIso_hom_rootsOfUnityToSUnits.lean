-- Prove2me | Theorems.hex_57.hex_68.Thm_GroundTheory_ProfCoh_gsRootsOfUnityIso_hom_rootsOfUnityToSUnits
-- name    : GroundTheory.ProfCoh.gsRootsOfUnityIso_hom_rootsOfUnityToSUnits
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:26:20.422742+00:00
-- url     : https://prove2.me/theorems/5768a210-3f00-5f96-a1b7-e9a5f1c99ba0
-- title:
--   Prof Coh: gs Roots Of Unity Iso hom roots Of Unity To SUnits
-- statement:
--   The Prof Coh construction uses the gs Roots Of Unity Iso hom roots Of Unity To SUnits property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseChangeModules.lean#L201-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseChangeModules.lean#L201-L210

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
variable {F L Ω : Type u} [Field F] [NumberField F] [Field L] [NumberField L] [Field Ω]
  [Algebra F L] [Algebra F Ω] [Algebra L Ω] [IsScalarTower F L Ω] [IsGalois F Ω]
variable (S : Set (HeightOneSpectrum (𝓞 F)))
  (hL : ∀ x : L, algebraMap L Ω x ∈ maxUnramifiedOutside F Ω S)

theorem GroundTheory.ProfCoh.gsRootsOfUnityIso_hom_rootsOfUnityToSUnits (n : ℕ) [NeZero n] :
    (gsRootsOfUnityIso S hL n).hom ≫ (Rep.resFunctor _).map
        (rootsOfUnityToSUnits (placesOver S) (maxUnramifiedOutside L Ω (placesOver S)) n) =
      (Rep.resFunctor _).map (rootsOfUnityToSUnits S (maxUnramifiedOutside F Ω S) n) ≫
        (gsSUnitsIso S hL).hom := by sorry

-- Prove2me | Theorems.hex_61.hex_85.Thm_GroundTheory_ProfCoh_map_two_injective_of_surjective
-- name    : GroundTheory.ProfCoh.map_two_injective_of_surjective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T13:48:46.044767+00:00
-- url     : https://prove2.me/theorems/61852a1d-a67b-5ea4-8edd-43fe47064d39
-- title:
--   Prof Coh: map two injective of surjective
-- statement:
--   The Prof Coh construction uses the map two injective of surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GaloisCohomology/BrauerInflation.lean#L19-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GaloisCohomology/BrauerInflation.lean#L19-L55

import Mathlib
import Definitions.hex_f3.hex_e4.Def_GroundTheory_TateCohomology_InfRes
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
import Definitions.hex_1f.hex_35.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Brauer
import Definitions.hex_57.hex_27.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_IsZeroGroupCohomologyQuotientToInvariantsGalAdd
import Definitions.hex_d1.hex_2e.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_BrauerInflationDefs
import Definitions.hex_77.hex_ec.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_BrauerInflation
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
open CategoryTheory Limits groupCohomology IntermediateField
universe u
variable {k Q P : Type u} [CommRing k] [Group Q] [Group P]

theorem GroundTheory.ProfCoh.map_two_injective_of_surjective (f : Q →* P) (hf : Function.Surjective f)
    {B : Rep.{u} k P} {A : Rep.{u} k Q} (φ : Rep.res f B ⟶ A) (hφ : Function.Injective φ.hom)
    (hrange : ∀ a : A, (∀ s ∈ f.ker, A.ρ s a = a) → ∃ b, φ.hom b = a)
    (h1 : IsZero (groupCohomology (Rep.res f.ker.subtype A) 1)) :
    Function.Injective (groupCohomology.map f φ 2).hom := by sorry

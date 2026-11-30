-- Prove2me | Theorems.hex_c1.hex_aa.Thm_GroundTheory_ProfCoh_cochainsMapAlong_comp
-- name    : GroundTheory.ProfCoh.cochainsMapAlong_comp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T07:35:52.403764+00:00
-- url     : https://prove2.me/theorems/c1aacf97-4773-4e87-a34c-c0dbc1f148f3
-- title:
--   Prof Coh: cochains Map Along comp
-- statement:
--   The Prof Coh construction uses the cochains Map Along comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologyFunctoriality.lean#L99-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologyFunctoriality.lean#L99-L104

import Mathlib
import Definitions.hex_a7.hex_08.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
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
open CategoryTheory
universe u
variable {k G H K : Type u} [CommRing k] [Group G] [Group H] [Group K]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K]
variable [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalGroup K]
variable {A : Rep.{u} k G} {B : Rep.{u} k H} [IsDiscreteRep A] [IsDiscreteRep B]
  (φ : H →* G) (hφ : Continuous φ) (f : Rep.res φ A ⟶ B)

theorem GroundTheory.ProfCoh.cochainsMapAlong_comp {C : Rep.{u} k K} [IsDiscreteRep C] (ψ : K →* H) (hψ : Continuous ψ)
    (g : Rep.res ψ B ⟶ C) :
    cochainsMapAlong (φ.comp ψ) (hφ.comp hψ) ((Rep.resFunctor ψ).map f ≫ g) =
      cochainsMapAlong φ hφ f ≫ cochainsMapAlong ψ hψ g := by sorry

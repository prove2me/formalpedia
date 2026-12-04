-- Prove2me | Theorems.hex_a2.hex_5f.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_h0Class
-- name    : GroundTheory.ProfCoh.cohomologyMapAlong_h0Class
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:37:55.048827+00:00
-- url     : https://prove2.me/theorems/a25f621b-c42b-5daf-b39f-4e125b52710d
-- title:
--   Prof Coh: cohomology Map Along h0 Class
-- statement:
--   The Prof Coh construction uses the cohomology Map Along h0 Class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseFormal.lean#L152-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseFormal.lean#L152-L166

import Mathlib
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
import Definitions.hex_f2.hex_58.Def_GroundTheory_ProfiniteCohomology_CupProducts_Graded
import Definitions.hex_55.hex_7f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Induced
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_c6.hex_16.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseFormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {k K : Type u} [CommRing k] [Group K] [TopologicalSpace K] [IsTopologicalGroup K]

theorem GroundTheory.ProfCoh.cohomologyMapAlong_h0Class {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (ψ : K →* G) (hψ : Continuous ψ) (A : Rep.{u} k G) [IsDiscreteRep A] [IsDiscreteRep (Rep.res ψ A)]
    (a : A) (ha : ∀ g : G, A.ρ g a = a) :
    (cohomologyMapAlong ψ hψ (𝟙 (Rep.res ψ A)) 0).hom (h0Class A a ha) =
      h0Class (Rep.res ψ A) a (fun g => ha (ψ g)) := by sorry

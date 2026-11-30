-- Prove2me | Theorems.hex_c9.hex_69.Thm_GroundTheory_ProfCoh_cohomologyInfl_eq
-- name    : GroundTheory.ProfCoh.cohomologyInfl_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:18:19.74215+00:00
-- url     : https://prove2.me/theorems/c96977fa-6bd5-54c2-ac43-1c2fb1f4bf79
-- title:
--   Prof Coh: cohomology Infl eq
-- statement:
--   The Prof Coh construction uses the cohomology Infl eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologyFunctoriality.lean#L215-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologyFunctoriality.lean#L215-L218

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
variable (A : Rep.{u} k G) [IsDiscreteRep A]

theorem GroundTheory.ProfCoh.cohomologyInfl_eq (N : Subgroup G) [N.Normal] (n : ℕ) :
    cohomologyInfl A N n = cohomologyMapAlong (QuotientGroup.mk' N) (continuous_quotientGroup_mk' N)
      (Rep.ofHom (A.ρ.quotientToInvariants_lift N)) n := by sorry

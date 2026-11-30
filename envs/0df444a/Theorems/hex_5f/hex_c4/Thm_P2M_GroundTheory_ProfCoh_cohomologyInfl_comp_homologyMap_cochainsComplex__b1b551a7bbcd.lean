-- Prove2me | Theorems.hex_5f.hex_c4.Thm_P2M_GroundTheory_ProfCoh_cohomologyInfl_comp_homologyMap_cochainsComplex__b1b551a7bbcd
-- name    : P2M_GroundTheory_ProfCoh_cohomologyInfl_comp_homologyMap_cochainsComplex__b1b551a7bbcd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:39:09.34605+00:00
-- url     : https://prove2.me/theorems/5fc4bfeb-3636-567b-830a-a518010e9098
-- title:
--   P2 M Ground Theory Prof Coh cohomology Infl comp homology Map cochains Complex  b1b551a7bbcd: P2 M Ground Theory Prof Coh cohomology Infl comp homology Map cochains Complex  b1b551a7bbcd
-- statement:
--   The P2 M Ground Theory Prof Coh cohomology Infl comp homology Map cochains Complex  b1b551a7bbcd construction uses the P2 M Ground Theory Prof Coh cohomology Infl comp homology Map cochains Complex  b1b551a7bbcd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologyFunctoriality.lean#L221-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologyFunctoriality.lean#L221-L227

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

theorem P2M_GroundTheory_ProfCoh_cohomologyInfl_comp_homologyMap_cochainsComplex__b1b551a7bbcd (N : Subgroup G) [N.Normal] (n : ℕ) :
    cohomologyInfl A N n ≫ (HomologicalComplex.homologyMap (cochainsComplexι A) n :
        cohomology A n ⟶ groupCohomology A n) =
      (HomologicalComplex.homologyMap (cochainsComplexι (A.quotientToInvariants N)) n :
        cohomology (A.quotientToInvariants N) n ⟶ groupCohomology (A.quotientToInvariants N) n) ≫
        groupCohomology.map (QuotientGroup.mk' N) (Rep.ofHom (A.ρ.quotientToInvariants_lift N)) n := by sorry

alias «GroundTheory».«ProfCoh».«cohomologyInfl_comp_homologyMap_cochainsComplexι» := P2M_GroundTheory_ProfCoh_cohomologyInfl_comp_homologyMap_cochainsComplex__b1b551a7bbcd

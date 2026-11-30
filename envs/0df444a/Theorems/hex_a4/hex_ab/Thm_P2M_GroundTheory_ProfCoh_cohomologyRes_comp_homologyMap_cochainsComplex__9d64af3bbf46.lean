-- Prove2me | Theorems.hex_a4.hex_ab.Thm_P2M_GroundTheory_ProfCoh_cohomologyRes_comp_homologyMap_cochainsComplex__9d64af3bbf46
-- name    : P2M_GroundTheory_ProfCoh_cohomologyRes_comp_homologyMap_cochainsComplex__9d64af3bbf46
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:22:47.771355+00:00
-- url     : https://prove2.me/theorems/a4ab86ed-fb5a-4418-a7fb-602054b1212e
-- title:
--   P2 M Ground Theory Prof Coh cohomology Res comp homology Map cochains Complex  9d64af3bbf46: P2 M Ground Theory Prof Coh cohomology Res comp homology Map cochains Complex  9d64af3bbf46
-- statement:
--   The P2 M Ground Theory Prof Coh cohomology Res comp homology Map cochains Complex  9d64af3bbf46 construction uses the P2 M Ground Theory Prof Coh cohomology Res comp homology Map cochains Complex  9d64af3bbf46 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologyFunctoriality.lean#L196-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologyFunctoriality.lean#L196-L202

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

theorem P2M_GroundTheory_ProfCoh_cohomologyRes_comp_homologyMap_cochainsComplex__9d64af3bbf46 (S : Subgroup G) (n : ℕ) :
    cohomologyRes A S n ≫
      (HomologicalComplex.homologyMap (cochainsComplexι (Rep.res S.subtype A)) n :
        cohomology (Rep.res S.subtype A) n ⟶ groupCohomology (Rep.res S.subtype A) n) =
      (HomologicalComplex.homologyMap (cochainsComplexι A) n :
        cohomology A n ⟶ groupCohomology A n) ≫ groupCohomology.map S.subtype (𝟙 _) n := by sorry

alias «GroundTheory».«ProfCoh».«cohomologyRes_comp_homologyMap_cochainsComplexι» := P2M_GroundTheory_ProfCoh_cohomologyRes_comp_homologyMap_cochainsComplex__9d64af3bbf46

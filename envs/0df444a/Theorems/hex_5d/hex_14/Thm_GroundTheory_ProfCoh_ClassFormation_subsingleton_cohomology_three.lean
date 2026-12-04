-- Prove2me | Theorems.hex_5d.hex_14.Thm_GroundTheory_ProfCoh_ClassFormation_subsingleton_cohomology_three
-- name    : GroundTheory.ProfCoh.ClassFormation.subsingleton_cohomology_three
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T13:49:16.772155+00:00
-- url     : https://prove2.me/theorems/5d14ceb3-57b3-51ba-b225-5cf9387b8f4d
-- title:
--   Class Formation: subsingleton cohomology three
-- statement:
--   The Class Formation construction uses the subsingleton cohomology three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/FiniteVanishing/FormationThree.lean#L46-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/FiniteVanishing/FormationThree.lean#L46-L52

import Mathlib
import Definitions.hex_73.hex_7a.Def_GroundTheory_ProfiniteCohomology_ClassFormations
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
import Definitions.hex_df.hex_1d.Def_GroundTheory_ProfiniteCohomology_ShapiroDefs
import Definitions.hex_c3.hex_80.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_TateThree
import Definitions.hex_72.hex_6f.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_FormationThree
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
open CategoryTheory Limits
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]
variable {C : Rep.{0} (ULift.{0} ℤ) G} [IsDiscreteRep C] (F : ClassFormation C)
include F

theorem GroundTheory.ProfCoh.ClassFormation.subsingleton_cohomology_three (U : OpenSubgroup G) :
    Subsingleton (cohomology (Rep.res (U : Subgroup G).subtype C) 3) := by sorry

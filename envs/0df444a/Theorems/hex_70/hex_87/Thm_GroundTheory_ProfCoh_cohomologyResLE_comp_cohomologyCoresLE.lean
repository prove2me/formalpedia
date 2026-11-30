-- Prove2me | Theorems.hex_70.hex_87.Thm_GroundTheory_ProfCoh_cohomologyResLE_comp_cohomologyCoresLE
-- name    : GroundTheory.ProfCoh.cohomologyResLE_comp_cohomologyCoresLE
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T21:08:55.990133+00:00
-- url     : https://prove2.me/theorems/70876ce9-efd7-5f12-9dca-0e7acd0d259a
-- title:
--   Prof Coh: cohomology Res LE comp cohomology Cores LE
-- statement:
--   The Prof Coh construction uses the cohomology Res LE comp cohomology Cores LE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/CorestrictionDefs.lean#L56-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/CorestrictionDefs.lean#L56-L61

import Mathlib
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
import Definitions.hex_70.hex_4f.Def_GroundTheory_ProfiniteCohomology_ClassFormations_CorestrictionDefs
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
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G] (C : Rep.{u} k G) [IsDiscreteRep C]

theorem GroundTheory.ProfCoh.cohomologyResLE_comp_cohomologyCoresLE {U V : OpenSubgroup G} (h : V ≤ U) (n : ℕ) :
    cohomologyResLE C (show (V : Subgroup G) ≤ U from h) n ≫ cohomologyCoresLE C h n =
      (V : Subgroup G).relIndex U • 𝟙 _ := by sorry

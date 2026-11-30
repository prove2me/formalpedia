-- Prove2me | Theorems.hex_69.hex_a9.Thm_GroundTheory_ProfCoh_PreClassFormation_inv_cohomologyCoresLE_cohomologyResLE
-- name    : GroundTheory.ProfCoh.PreClassFormation.inv_cohomologyCoresLE_cohomologyResLE
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:30:00.743686+00:00
-- url     : https://prove2.me/theorems/69a9f4b6-6ff6-53f1-ae8b-af51dcb45747
-- title:
--   Pre Class Formation: inv cohomology Cores LE cohomology Res LE
-- statement:
--   The Pre Class Formation construction uses the inv cohomology Cores LE cohomology Res LE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/Corestriction.lean#L31-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/Corestriction.lean#L31-L35

import Mathlib
import Definitions.hex_70.hex_4f.Def_GroundTheory_ProfiniteCohomology_ClassFormations_CorestrictionDefs
import Definitions.hex_73.hex_7a.Def_GroundTheory_ProfiniteCohomology_ClassFormations
import Definitions.hex_b2.hex_08.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Corestriction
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
open GroundTheory.ProfCoh.PreClassFormation
variable [CompactSpace G] {C : Rep.{u} k G} [IsDiscreteRep C] (F : PreClassFormation C)
  {U V : OpenSubgroup G} (hVU : V ≤ U)

theorem GroundTheory.ProfCoh.PreClassFormation.inv_cohomologyCoresLE_cohomologyResLE (x : H2Open C U) :
    F.inv U ((cohomologyCoresLE C hVU 2).hom
        ((cohomologyResLE C (show (V : Subgroup G) ≤ U from hVU) 2).hom x)) =
      F.inv V ((cohomologyResLE C (show (V : Subgroup G) ≤ U from hVU) 2).hom x) := by sorry

-- Prove2me | Theorems.hex_d2.hex_10.Thm_GroundTheory_ProfCoh_PreClassFormation_inv_cohomologyCoresLE_of
-- name    : GroundTheory.ProfCoh.PreClassFormation.inv_cohomologyCoresLE_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:30:03.584276+00:00
-- url     : https://prove2.me/theorems/d210559b-32e3-5cf6-93f5-a5b85cc0cd74
-- title:
--   Pre Class Formation: inv cohomology Cores LE of
-- statement:
--   The Pre Class Formation construction uses the inv cohomology Cores LE of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/Corestriction.lean#L44-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/Corestriction.lean#L44-L49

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

theorem GroundTheory.ProfCoh.PreClassFormation.inv_cohomologyCoresLE_of (hVinj : Function.Injective (F.inv V)) {x : H2Open C V}
    (hx : ∃ y : H2Open C U, (V : Subgroup G).relIndex U • F.inv U y = F.inv V x) :
    F.inv U ((cohomologyCoresLE C hVU 2).hom x) = F.inv V x := by sorry

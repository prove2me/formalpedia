-- Prove2me | Theorems.hex_98.hex_5d.Thm_GroundTheory_ProfCoh_cohomologyRes_subgroupOf_surjective
-- name    : GroundTheory.ProfCoh.cohomologyRes_subgroupOf_surjective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:39:55.018725+00:00
-- url     : https://prove2.me/theorems/985dc3e4-d067-5772-85fe-5d1a3e350abe
-- title:
--   Prof Coh: cohomology Res subgroup Of surjective
-- statement:
--   The Prof Coh construction uses the cohomology Res subgroup Of surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/SubsingletonCohomologyOneGalUnitsSubgroupOf.lean#L21-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/SubsingletonCohomologyOneGalUnitsSubgroupOf.lean#L21-L32

import Mathlib
import Definitions.hex_00.hex_dc.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_ConjAction
import Definitions.hex_e7.hex_1a.Def_GroundTheory_ProfiniteCohomology_LocalClassFormationAlt
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_6a.hex_fa.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_SubsingletonCohomologyOneGalUnitsSubgroupOf
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c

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
  [CompactSpace G] {C : Rep.{u} k G} [IsDiscreteRep C]
omit [CompactSpace G]

theorem GroundTheory.ProfCoh.cohomologyRes_subgroupOf_surjective {U V : OpenSubgroup G} (h : V ≤ U) (n : ℕ)
    (hs : Function.Surjective (cohomologyResLE C (show (V : Subgroup G) ≤ U from h) n).hom) :
    Function.Surjective
      (cohomologyRes (Rep.res (U : Subgroup G).subtype C) ((V : Subgroup G).subgroupOf U) n).hom := by sorry

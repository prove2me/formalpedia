-- Prove2me | Theorems.hex_a0.hex_fb.Thm_GroundTheory_ProfCoh_cohomologyCoresLE_naturality
-- name    : GroundTheory.ProfCoh.cohomologyCoresLE_naturality
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T08:52:25.870616+00:00
-- url     : https://prove2.me/theorems/a0fb7319-e47d-5d02-a5a1-94c6ade6971e
-- title:
--   Prof Coh: cohomology Cores LE naturality
-- statement:
--   The Prof Coh construction uses the cohomology Cores LE naturality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalTateDuality/InjectiveCohomologyMapKummerSeqOpenFTwo.lean#L47-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalTateDuality/InjectiveCohomologyMapKummerSeqOpenFTwo.lean#L47-L65

import Mathlib
import Definitions.hex_e7.hex_1a.Def_GroundTheory_ProfiniteCohomology_LocalClassFormationAlt
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_e7.hex_8b.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_QuotientToInvariantsFunctorPreservesZeroMorphism
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_3c.hex_35.Def_GroundTheory_ProfiniteCohomology_LocalTateDuality_InjectiveCohomologyMapKummerSeqOpenFTwo
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
open GroundTheory.ProfCoh.InjectiveKummerSupport
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

theorem GroundTheory.ProfCoh.cohomologyCoresLE_naturality {A B : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B]
    (φ : A ⟶ B) {U V : OpenSubgroup G} (h : V ≤ U) (n : ℕ) :
    cohomologyCoresLE A h n ≫ cohomologyMap ((Rep.resFunctor (U : Subgroup G).subtype).map φ) n =
      cohomologyMap ((Rep.resFunctor (V : Subgroup G).subtype).map φ) n ≫
        cohomologyCoresLE B h n := by sorry

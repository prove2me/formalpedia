-- Prove2me | Theorems.hex_58.hex_7a.Thm_GroundTheory_ProfCoh_cohomologyCoresLE_cohomologyMap
-- name    : GroundTheory.ProfCoh.cohomologyCoresLE_cohomologyMap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T08:53:44.68417+00:00
-- url     : https://prove2.me/theorems/587a2f2d-2907-51f4-b9e9-ad8b43aef1be
-- title:
--   Prof Coh: cohomology Cores LE cohomology Map
-- statement:
--   The Prof Coh construction uses the cohomology Cores LE cohomology Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalTateDuality/InjectiveCohomologyMapKummerSeqOpenFTwo.lean#L67-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalTateDuality/InjectiveCohomologyMapKummerSeqOpenFTwo.lean#L67-L74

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

theorem GroundTheory.ProfCoh.cohomologyCoresLE_cohomologyMap {A B : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B]
    (φ : A ⟶ B) {U V : OpenSubgroup G} (h : V ≤ U) (n : ℕ)
    (x : cohomology (Rep.res (V : Subgroup G).subtype A) n) :
    (cohomologyCoresLE B h n).hom
        ((cohomologyMap ((Rep.resFunctor (V : Subgroup G).subtype).map φ) n).hom x) =
      (cohomologyMap ((Rep.resFunctor (U : Subgroup G).subtype).map φ) n).hom
        ((cohomologyCoresLE A h n).hom x) := by sorry

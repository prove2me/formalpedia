-- Prove2me | Theorems.hex_aa.hex_a7.Thm_GroundTheory_ProfCoh_rightUnitor_quotientToInvariants
-- name    : GroundTheory.ProfCoh.rightUnitor_quotientToInvariants
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:45:53.504401+00:00
-- url     : https://prove2.me/theorems/aaa7e1b4-75f7-51a3-b20d-a3dc7d4a7ae2
-- title:
--   Prof Coh: right Unitor quotient To Invariants
-- statement:
--   The Prof Coh construction uses the right Unitor quotient To Invariants property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/SubsingletonCohomologyTopOfThreeLeInt.lean#L59-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/SubsingletonCohomologyTopOfThreeLeInt.lean#L59-L65

import Mathlib
import Definitions.hex_e5.hex_25.Def_GroundTheory_ProfiniteCohomology_ClassFormations_HighFinite
import Definitions.hex_72.hex_6f.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_FormationThree
import Definitions.hex_29.hex_e6.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolDefs
import Definitions.hex_97.hex_cf.Def_GroundTheory_ProfiniteCohomology_CupProducts_GroupCohomology
import Definitions.hex_c9.hex_9f.Def_GroundTheory_ProfiniteCohomology_ClassFormations_SubsingletonCohomologyTopOfThreeLeInt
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
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits MonoidalCategory groupCohomology
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]
variable {C : Rep.{0} ℤ G} [IsDiscreteRep C] (F : ClassFormation C)

theorem GroundTheory.ProfCoh.rightUnitor_quotientToInvariants {k H : Type} [CommRing k] [Group H] (A : Rep.{0} k H)
    (N : Subgroup H) [N.Normal] :
    ((𝟙 (A.quotientToInvariants N) ⊗ₘ trivialToInvariantsHom (k := k) N) ≫
        invariantsTensorHom A (Rep.trivial k H k) N ≫
        (Rep.quotientToInvariantsFunctor k N).map (ρ_ A).hom).hom.toLinearMap =
      (ρ_ (A.quotientToInvariants N)).hom.hom.toLinearMap := by sorry

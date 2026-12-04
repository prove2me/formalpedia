-- Prove2me | Theorems.hex_d9.hex_47.Thm_GroundTheory_ProfCoh_map_invariantsMap_braiding_map_invariantsTensorHom_cupH
-- name    : GroundTheory.ProfCoh.map_invariantsMap_braiding_map_invariantsTensorHom_cupH
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T05:39:05.548487+00:00
-- url     : https://prove2.me/theorems/d9473e6a-9bb0-58df-95d1-c38ea732e80b
-- title:
--   Prof Coh: map invariants Map braiding map invariants Tensor Hom cup H
-- statement:
--   The Prof Coh construction uses the map invariants Map braiding map invariants Tensor Hom cup H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/Graded.lean#L43-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/Graded.lean#L43-L53

import Mathlib
import Definitions.hex_97.hex_cf.Def_GroundTheory_ProfiniteCohomology_CupProducts_GroupCohomology
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
import Definitions.hex_ea.hex_6c.Def_GroundTheory_TateCohomology_CupGraded
import Definitions.hex_f2.hex_58.Def_GroundTheory_ProfiniteCohomology_CupProducts_Graded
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
open CategoryTheory MonoidalCategory TensorProduct
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (N : Subgroup G) [N.Normal]
omit [TopologicalSpace G] [IsTopologicalGroup G]

theorem GroundTheory.ProfCoh.map_invariantsMap_braiding_map_invariantsTensorHom_cupH {A B : Rep.{u} k G} {p q n : ℕ}
    (h : p + q = n) (h' : q + p = n) (x : groupCohomology (A.quotientToInvariants N) p)
    (y : groupCohomology (B.quotientToInvariants N) q) :
    groupCohomology.map (MonoidHom.id _) (invariantsMap N (β_ A B).hom) n
        (groupCohomology.map (MonoidHom.id _) (invariantsTensorHom A B N) n
          (GroundTheory.GroupCoh.cupH h x y)) =
      (-1 : k) ^ (p * q) • groupCohomology.map (MonoidHom.id _) (invariantsTensorHom B A N) n
        (GroundTheory.GroupCoh.cupH h' y x) := by sorry

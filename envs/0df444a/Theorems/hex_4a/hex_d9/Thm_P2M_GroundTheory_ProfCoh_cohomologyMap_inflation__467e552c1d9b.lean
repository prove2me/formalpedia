-- Prove2me | Theorems.hex_4a.hex_d9.Thm_P2M_GroundTheory_ProfCoh_cohomologyMap_inflation__467e552c1d9b
-- name    : P2M_GroundTheory_ProfCoh_cohomologyMap_inflation__467e552c1d9b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T05:40:46.512697+00:00
-- url     : https://prove2.me/theorems/4ad9d02c-6808-505d-9505-479afa2b53e6
-- title:
--   P2 M Ground Theory Prof Coh cohomology Map inflation  467e552c1d9b: P2 M Ground Theory Prof Coh cohomology Map inflation  467e552c1d9b
-- statement:
--   The P2 M Ground Theory Prof Coh cohomology Map inflation  467e552c1d9b construction uses the P2 M Ground Theory Prof Coh cohomology Map inflation  467e552c1d9b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/Graded.lean#L34-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/Graded.lean#L34-L39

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

theorem P2M_GroundTheory_ProfCoh_cohomologyMap_inflation__467e552c1d9b (U : OpenNormalSubgroup G) {A A' : Rep.{u} k G}
    [IsDiscreteRep A] [IsDiscreteRep A'] (f : A ⟶ A') {n : ℕ}
    (x : groupCohomology (A.quotientToInvariants (U : Subgroup G)) n) :
    cohomologyMap f n (inflation A U n x) =
      inflation A' U n (groupCohomology.map (MonoidHom.id _) (invariantsMap (U : Subgroup G) f) n x) := by sorry

alias «GroundTheory».«ProfCoh».«cohomologyMap_inflation'» := P2M_GroundTheory_ProfCoh_cohomologyMap_inflation__467e552c1d9b

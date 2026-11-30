-- Prove2me | Theorems.hex_65.hex_1b.Thm_P2M_GroundTheory_ProfCoh_cohomologyToGroupCohomology_cohomology__5a20e63eee23
-- name    : P2M_GroundTheory_ProfCoh_cohomologyToGroupCohomology_cohomology__5a20e63eee23
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:33:14.329663+00:00
-- url     : https://prove2.me/theorems/651b6762-969a-5cfc-996c-20e45c0c34e1
-- title:
--   P2 M Ground Theory Prof Coh cohomology To Group Cohomology cohomology  5a20e63eee23: P2 M Ground Theory Prof Coh cohomology To Group Cohomology cohomology  5a20e63eee23
-- statement:
--   The P2 M Ground Theory Prof Coh cohomology To Group Cohomology cohomology  5a20e63eee23 construction uses the P2 M Ground Theory Prof Coh cohomology To Group Cohomology cohomology  5a20e63eee23 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/GroupCohomology.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/GroupCohomology.lean#L21-L24

import Mathlib
import Definitions.hex_de.hex_e1.Def_GroundTheory_ProfiniteCohomology_CupProducts_Functoriality
import Definitions.hex_c1.hex_65.Def_GroundTheory_ProfiniteCohomology_ColimitDefs
import Definitions.hex_75.hex_13.Def_GroundTheory_TateCohomology_CupProduct
import Definitions.hex_97.hex_cf.Def_GroundTheory_ProfiniteCohomology_CupProducts_GroupCohomology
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
variable {A B : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B] {p q n : ℕ}

theorem P2M_GroundTheory_ProfCoh_cohomologyToGroupCohomology_cohomology__5a20e63eee23 (x : cocycles A p) :
    cohomologyToGroupCohomology A p (cohomologyπ A p x) =
      groupCohomology.π A p (HomologicalComplex.cyclesMap (cochainsComplexι A) p x) := by sorry

alias «GroundTheory».«ProfCoh».«cohomologyToGroupCohomology_cohomologyπ» := P2M_GroundTheory_ProfCoh_cohomologyToGroupCohomology_cohomology__5a20e63eee23

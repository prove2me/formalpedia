-- Prove2me | Theorems.hex_c5.hex_ed.Thm_P2M_GroundTheory_ProfCoh_cohomologyMap_cohomology__80579e690d8c
-- name    : P2M_GroundTheory_ProfCoh_cohomologyMap_cohomology__80579e690d8c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:31:11.912499+00:00
-- url     : https://prove2.me/theorems/c5ed6cc1-5ed5-4dda-9e19-a850328101e6
-- title:
--   P2 M Ground Theory Prof Coh cohomology Map cohomology  80579e690d8c: P2 M Ground Theory Prof Coh cohomology Map cohomology  80579e690d8c
-- statement:
--   The P2 M Ground Theory Prof Coh cohomology Map cohomology  80579e690d8c construction uses the P2 M Ground Theory Prof Coh cohomology Map cohomology  80579e690d8c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/Cocycles.lean#L55-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/Cocycles.lean#L55-L58

import Mathlib
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CupProducts
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
import Definitions.hex_5e.hex_33.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_Naturality
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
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
open CategoryTheory MonoidalCategory groupCohomology
universe u
variable {k G H : Type u} [CommRing k] [Group G] [Group H] [TopologicalSpace G]
  [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
variable {A : Rep.{u} k G} [IsDiscreteRep A] {p : ℕ}
variable {B : Rep.{u} k G} [IsDiscreteRep B]
omit [IsTopologicalGroup H]

theorem P2M_GroundTheory_ProfCoh_cohomologyMap_cohomology__80579e690d8c (f : A ⟶ B) (x : _root_.GroundTheory.ProfCoh.cocycles A p) :
    cohomologyMap f p (cohomologyπ A p x) =
      cohomologyπ B p (HomologicalComplex.cyclesMap (cochainsMap f) p x) := by sorry

alias «GroundTheory».«ProfCoh».«cohomologyMap_cohomologyπ» := P2M_GroundTheory_ProfCoh_cohomologyMap_cohomology__80579e690d8c

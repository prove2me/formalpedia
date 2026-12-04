-- Prove2me | Theorems.hex_70.hex_b4.Thm_P2M_GroundTheory_ProfCoh_OrderTwo_cohomology__one_eq_zero_iff_a5109da9701e
-- name    : P2M_GroundTheory_ProfCoh_OrderTwo_cohomology__one_eq_zero_iff_a5109da9701e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T17:55:57.966509+00:00
-- url     : https://prove2.me/theorems/70b494a2-a604-5340-818c-804a33b75733
-- title:
--   P2 M Ground Theory Prof Coh Order Two cohomology  one eq zero iff a5109da9701e: P2 M Ground Theory Prof Coh Order Two cohomology  one eq zero iff a5109da9701e
-- statement:
--   The P2 M Ground Theory Prof Coh Order Two cohomology  one eq zero iff a5109da9701e construction uses the P2 M Ground Theory Prof Coh Order Two cohomology  one eq zero iff a5109da9701e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/OrderTwo.lean#L121-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/OrderTwo.lean#L121-L138

import Mathlib
import Definitions.hex_e0.hex_da.Def_GroundTheory_ProfiniteCohomology_CyclicCupBrauer
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Definitions.hex_5f.hex_6d.Def_GroundTheory_ProfiniteCohomology_RealPlaces_OrderTwo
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
open CategoryTheory groupCohomology
open GroundTheory.ProfCoh.OrderTwo
variable {k G : Type} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{0} k G) [IsDiscreteRep A]
variable [DiscreteTopology G]

theorem P2M_GroundTheory_ProfCoh_OrderTwo_cohomology__one_eq_zero_iff_a5109da9701e (z : _root_.GroundTheory.ProfCoh.cocycles A 1) :
    cohomologyπ A 1 z = 0 ↔
      ∃ m : A, ∀ g : G, cochainOf A (cocycleι A 1 z) ![g] = A.ρ g m - m := by sorry

alias «GroundTheory».«ProfCoh».«OrderTwo».«cohomologyπ_one_eq_zero_iff» := P2M_GroundTheory_ProfCoh_OrderTwo_cohomology__one_eq_zero_iff_a5109da9701e

-- Prove2me | Theorems.hex_53.hex_e9.Thm_P2M_GroundTheory_ProfCoh_OrderTwo_cohomology__cocycleOne_eq_zero_iff_5e35c772561d
-- name    : P2M_GroundTheory_ProfCoh_OrderTwo_cohomology__cocycleOne_eq_zero_iff_5e35c772561d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T17:56:03.240187+00:00
-- url     : https://prove2.me/theorems/53e94bac-d0af-5221-a0b0-3696844de055
-- title:
--   P2 M Ground Theory Prof Coh Order Two cohomology  cocycle One eq zero iff 5e35c772561d: P2 M Ground Theory Prof Coh Order Two cohomology  cocycle One eq zero iff 5e35c772561d
-- statement:
--   The P2 M Ground Theory Prof Coh Order Two cohomology  cocycle One eq zero iff 5e35c772561d construction uses the P2 M Ground Theory Prof Coh Order Two cohomology  cocycle One eq zero iff 5e35c772561d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/OrderTwo.lean#L239-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/OrderTwo.lean#L239-L249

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
  [DiscreteTopology G] (A : Rep.{0} k G) [IsDiscreteRep A] {c : G}
  (hG : ∀ g : G, g = 1 ∨ g = c) (hc : c ≠ 1)
include hG

theorem P2M_GroundTheory_ProfCoh_OrderTwo_cohomology__cocycleOne_eq_zero_iff_5e35c772561d (α : A) (hα : α + A.ρ c α = 0) :
    cohomologyπ A 1 (cocycleOne A hG hc α hα) = 0 ↔ ∃ m : A, α = A.ρ c m - m := by sorry

alias «GroundTheory».«ProfCoh».«OrderTwo».«cohomologyπ_cocycleOne_eq_zero_iff» := P2M_GroundTheory_ProfCoh_OrderTwo_cohomology__cocycleOne_eq_zero_iff_5e35c772561d

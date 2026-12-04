-- Prove2me | Theorems.hex_63.hex_0d.Thm_GroundTheory_ProfCoh_OrderTwo_exists_eq_cocycleTwo_of_normalized
-- name    : GroundTheory.ProfCoh.OrderTwo.exists_eq_cocycleTwo_of_normalized
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T17:56:02.551326+00:00
-- url     : https://prove2.me/theorems/630dfc85-1b58-50d7-a306-6e57d60724b7
-- title:
--   Order Two: exists eq cocycle Two of normalized
-- statement:
--   The Order Two construction uses the exists eq cocycle Two of normalized property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/OrderTwo.lean#L321-L338
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/OrderTwo.lean#L321-L338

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
include hG hc

theorem GroundTheory.ProfCoh.OrderTwo.exists_eq_cocycleTwo_of_normalized (z : _root_.GroundTheory.ProfCoh.cocycles A 2)
    (h1 : ∀ g, cochainOf A (cocycleι A 2 z) ![1, g] = 0)
    (h2 : ∀ g, cochainOf A (cocycleι A 2 z) ![g, 1] = 0) :
    ∃ ha : A.ρ c (cochainOf A (cocycleι A 2 z) ![c, c]) = cochainOf A (cocycleι A 2 z) ![c, c],
      z = cocycleTwo A hG hc _ ha := by sorry

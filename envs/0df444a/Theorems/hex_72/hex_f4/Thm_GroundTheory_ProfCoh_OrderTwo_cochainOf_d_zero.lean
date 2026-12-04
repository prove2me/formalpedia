-- Prove2me | Theorems.hex_72.hex_f4.Thm_GroundTheory_ProfCoh_OrderTwo_cochainOf_d_zero
-- name    : GroundTheory.ProfCoh.OrderTwo.cochainOf_d_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T17:56:02.882199+00:00
-- url     : https://prove2.me/theorems/72f4d285-d9d9-5e14-9a87-7a6483409103
-- title:
--   Order Two: cochain Of d zero
-- statement:
--   The Order Two construction uses the cochain Of d zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/OrderTwo.lean#L87-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/OrderTwo.lean#L87-L90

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

theorem GroundTheory.ProfCoh.OrderTwo.cochainOf_d_zero (w : (cochainsComplex A).X 0) (g : G) :
    cochainOf A (((cochainsComplex A).d 0 1).hom w) ![g] =
      A.ρ g (cochainOf A w Fin.elim0) - cochainOf A w Fin.elim0 := by sorry

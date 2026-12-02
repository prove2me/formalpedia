-- Prove2me | Theorems.hex_4d.hex_2b.Thm_GroundTheory_ProfCoh_dualityMap_cohomologyMap
-- name    : GroundTheory.ProfCoh.dualityMap_cohomologyMap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T11:05:18.448377+00:00
-- url     : https://prove2.me/theorems/4d2b5f02-9e02-52e7-83aa-40a9643f3f95
-- title:
--   Prof Coh: duality Map cohomology Map
-- statement:
--   The Prof Coh construction uses the duality Map cohomology Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality/CupPairingEvalPairingCohomologyMap.lean#L82-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality/CupPairingEvalPairingCohomologyMap.lean#L82-L87

import Mathlib
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_df.hex_1d.Def_GroundTheory_ProfiniteCohomology_ShapiroDefs
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_6e.hex_a4.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_CupPairingEvalPairingCohomologyMap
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
open CategoryTheory MonoidalCategory Limits
universe u
attribute [local instance 2000] Rep.hV2
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (D : Rep.{u} k G) [IsDiscreteRep D] {n m r s : ℕ} (h : r + s = m) (t : cohomology D m →+ ZMod n)

theorem GroundTheory.ProfCoh.dualityMap_cohomologyMap {A B : Rep.{u} k G} [IsDiscreteRep A]
    [IsDiscreteRep B] [IsDiscreteRep (dualRep D A)] [IsDiscreteRep (dualRep D B)] (f : A ⟶ B)
    (x : cohomology A r) (y : cohomology (dualRep D B) s) :
    dualityMap D h t B (cohomologyMap f r x) y =
      dualityMap D h t A x (cohomologyMap (dualMap D f) s y) := by sorry

-- Prove2me | Theorems.hex_a6.hex_c0.Thm_GroundTheory_ProfCoh_bijective_dualityMap_of_sum
-- name    : GroundTheory.ProfCoh.bijective_dualityMap_of_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T11:05:14.079419+00:00
-- url     : https://prove2.me/theorems/a6c01ba8-9e27-5fca-8aea-2759ac1020cd
-- title:
--   Prof Coh: bijective duality Map of sum
-- statement:
--   The Prof Coh construction uses the bijective duality Map of sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality/CupPairingEvalPairingCohomologyMap.lean#L89-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality/CupPairingEvalPairingCohomologyMap.lean#L89-L131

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

theorem GroundTheory.ProfCoh.bijective_dualityMap_of_sum {J : Type*} [Fintype J] (X : J → Rep.{u} k G)
    [∀ j, IsDiscreteRep (X j)] [∀ j, IsDiscreteRep (dualRep D (X j))] (P : Rep.{u} k G)
    [IsDiscreteRep P] [IsDiscreteRep (dualRep D P)] (i : ∀ j, X j ⟶ P) (p : ∀ j, P ⟶ X j)
    (hsum : ∑ j, p j ≫ i j = 𝟙 P) (hX : ∀ j, Function.Bijective (dualityMap D h t (X j))) :
    Function.Bijective (dualityMap D h t P) := by sorry

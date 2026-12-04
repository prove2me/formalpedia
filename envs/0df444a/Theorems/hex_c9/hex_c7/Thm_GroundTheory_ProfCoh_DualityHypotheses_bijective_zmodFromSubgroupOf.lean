-- Prove2me | Theorems.hex_c9.hex_c7.Thm_GroundTheory_ProfCoh_DualityHypotheses_bijective_zmodFromSubgroupOf
-- name    : GroundTheory.ProfCoh.DualityHypotheses.bijective_zmodFromSubgroupOf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T05:41:15.147139+00:00
-- url     : https://prove2.me/theorems/c9c70cd4-aa0c-5814-90a5-1a13d4118af1
-- title:
--   Duality Hypotheses: bijective zmod From Subgroup Of
-- statement:
--   The Duality Hypotheses construction uses the bijective zmod From Subgroup Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality.lean#L151-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality.lean#L151-L159

import Mathlib
import Definitions.hex_b7.hex_33.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Devissage
import Definitions.hex_7c.hex_56.Def_GroundTheory_ProfiniteCohomology_PoincareDuality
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
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {n : ℕ} {D : Rep.{u} (ULift.{u} ℤ) G} [IsDiscreteRep D]
open GroundTheory.ProfCoh.DualityHypotheses
variable (H : DualityHypotheses n D)
omit [CompactSpace G] [IsDiscreteRep D]

theorem GroundTheory.ProfCoh.DualityHypotheses.bijective_zmodFromSubgroupOf {U V : OpenSubgroup G} (hVU : V ≤ U) (m : ℕ) :
    Function.Bijective (cohomologyMapAlong
      (Subgroup.subgroupOfEquivOfLe (show (V : Subgroup G) ≤ U from hVU)).symm.toMonoidHom
      (continuous_subgroupOfEquivOfLe_symm _) (zmodSubgroupOfHom n hVU) m).hom := by sorry

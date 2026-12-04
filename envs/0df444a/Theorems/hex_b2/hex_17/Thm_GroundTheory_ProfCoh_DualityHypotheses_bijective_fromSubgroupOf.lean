-- Prove2me | Theorems.hex_b2.hex_17.Thm_GroundTheory_ProfCoh_DualityHypotheses_bijective_fromSubgroupOf
-- name    : GroundTheory.ProfCoh.DualityHypotheses.bijective_fromSubgroupOf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:34:11.243158+00:00
-- url     : https://prove2.me/theorems/b2173b7f-791b-532a-b395-7553323dd6f9
-- title:
--   Duality Hypotheses: bijective from Subgroup Of
-- statement:
--   The Duality Hypotheses construction uses the bijective from Subgroup Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality.lean#L80-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality.lean#L80-L87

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
omit [CompactSpace G]

theorem GroundTheory.ProfCoh.DualityHypotheses.bijective_fromSubgroupOf {U V : OpenSubgroup G} (hVU : V ≤ U) (C : Rep.{u} (ULift.{u} ℤ) G)
    [IsDiscreteRep C] (m : ℕ) : Function.Bijective (fromSubgroupOf hVU C m).hom := by sorry

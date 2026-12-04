-- Prove2me | Theorems.hex_b8.hex_57.Thm_GroundTheory_ProfCoh_DualityHypotheses_bijective_t_cohomologyCores_openSubgroupOf
-- name    : GroundTheory.ProfCoh.DualityHypotheses.bijective_t_cohomologyCores_openSubgroupOf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T05:41:16.698279+00:00
-- url     : https://prove2.me/theorems/b857cf5e-2386-5c63-a19a-6c1131930490
-- title:
--   Duality Hypotheses: bijective t cohomology Cores open Subgroup Of
-- statement:
--   The Duality Hypotheses construction uses the bijective t cohomology Cores open Subgroup Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality.lean#L110-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality.lean#L110-L119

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
include H

theorem GroundTheory.ProfCoh.DualityHypotheses.bijective_t_cohomologyCores_openSubgroupOf (U V : OpenSubgroup G) (hVU : V ≤ U) :
    Function.Bijective ((H.t U).toAddMonoidHom.comp
      (cohomologyCores (openSubgroupOf U V) (Rep.res (U : Subgroup G).subtype D) 2).hom.toAddMonoidHom) := by sorry

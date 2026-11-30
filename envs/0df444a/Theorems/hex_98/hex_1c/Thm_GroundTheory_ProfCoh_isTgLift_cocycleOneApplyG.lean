-- Prove2me | Theorems.hex_98.hex_1c.Thm_GroundTheory_ProfCoh_isTgLift_cocycleOneApplyG
-- name    : GroundTheory.ProfCoh.isTgLift_cocycleOneApplyG
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:43:01.216635+00:00
-- url     : https://prove2.me/theorems/981c2c70-e2ca-5df0-b0e3-77db8b8975bf
-- title:
--   Prof Coh: is Tg Lift cocycle One Apply G
-- statement:
--   The Prof Coh construction uses the is Tg Lift cocycle One Apply G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/FiveTerm.lean#L37-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/FiveTerm.lean#L37-L52

import Mathlib
import Definitions.hex_81.hex_df.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Transgression
import Definitions.hex_4f.hex_85.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_FiveTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{u} k G) [IsDiscreteRep A] (N : Subgroup G) [N.Normal]

theorem GroundTheory.ProfCoh.isTgLift_cocycleOneApplyG (y : cocycles A 1) :
    IsTgLift A N (cocycleOneApply A N ((cocyclesMapAlong N.subtype (continuous_subgroup_subtype N)
      (𝟙 _) 1).hom y)) (cocycleOneApplyG A y) := by sorry

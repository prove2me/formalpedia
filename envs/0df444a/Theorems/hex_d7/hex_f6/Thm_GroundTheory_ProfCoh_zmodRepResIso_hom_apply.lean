-- Prove2me | Theorems.hex_d7.hex_f6.Thm_GroundTheory_ProfCoh_zmodRepResIso_hom_apply
-- name    : GroundTheory.ProfCoh.zmodRepResIso_hom_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T00:27:31.210239+00:00
-- url     : https://prove2.me/theorems/d7f61ae1-30ac-5cdd-9bcd-571033536fc1
-- title:
--   Prof Coh: zmod Rep Res Iso hom apply
-- statement:
--   The Prof Coh construction uses the zmod Rep Res Iso hom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseTransportGS.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseTransportGS.lean#L27-L29

import Mathlib
import Definitions.hex_55.hex_a2.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseTransport
import Definitions.hex_5a.hex_5b.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseChange
import Definitions.hex_2b.hex_29.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_IsDiscreteRepResHomCoindRes
import Definitions.hex_6a.hex_0f.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseTransportGS
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c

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
open IsDedekindDomain NumberField CategoryTheory MonoidalCategory
universe u
noncomputable section
attribute [local instance 2000] Rep.hV2
variable {G G' : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group G']
  [TopologicalSpace G'] [IsTopologicalGroup G'] (θ : G ≃ₜ* G')
omit [IsTopologicalGroup G] [IsTopologicalGroup G']

theorem GroundTheory.ProfCoh.zmodRepResIso_hom_apply (n : ℕ) (a : ULift.{u} (ZMod n)) :
    (zmodRepResIso θ n).hom.hom (a : zmodRep.{u} G' n) = (a : zmodRep.{u} G n) := by sorry

-- Prove2me | Theorems.hex_90.hex_0d.Thm_GroundTheory_ProfCoh_cochainsComplex_d_liftCochain
-- name    : GroundTheory.ProfCoh.cochainsComplex_d_liftCochain
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:31:38.794786+00:00
-- url     : https://prove2.me/theorems/900d28a3-18ba-5aa6-8a7c-d8f6e13bc2ea
-- title:
--   Prof Coh: cochains Complex d lift Cochain
-- statement:
--   The Prof Coh construction uses the cochains Complex d lift Cochain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/TransgressionLift.lean#L93-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/TransgressionLift.lean#L93-L96

import Mathlib
import Definitions.hex_13.hex_9f.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_CohomologyResMemCohomologyConjInvariants
import Definitions.hex_a3.hex_c4.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Coinduced
import Definitions.hex_5d.hex_4d.Def_GroundTheory_ProfiniteCohomology_Bridge
import Definitions.hex_52.hex_4f.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_TransgressionLift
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
variable {k G : Type u} [CommRing k] [Group G]
variable [TopologicalSpace G] [IsTopologicalGroup G] (A : Rep.{u} k G) [IsDiscreteRep A]
  (N : Subgroup G) [N.Normal]

theorem GroundTheory.ProfCoh.cochainsComplex_d_liftCochain {y : G → A} (hy : IsLocallyConstant y) (g : Fin 2 → G) :
    (((cochainsComplex A).d 1 2).hom (liftCochain A hy)).1 g = tgDiff A y (g 0) (g 1) := by sorry

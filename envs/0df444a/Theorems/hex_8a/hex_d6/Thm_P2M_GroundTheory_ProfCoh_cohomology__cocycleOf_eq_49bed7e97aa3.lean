-- Prove2me | Theorems.hex_8a.hex_d6.Thm_P2M_GroundTheory_ProfCoh_cohomology__cocycleOf_eq_49bed7e97aa3
-- name    : P2M_GroundTheory_ProfCoh_cohomology__cocycleOf_eq_49bed7e97aa3
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:31:46.957175+00:00
-- url     : https://prove2.me/theorems/8ad69852-0fea-5be9-89d7-f94cbf3757a2
-- title:
--   P2 M Ground Theory Prof Coh cohomology  cocycle Of eq 49bed7e97aa3: P2 M Ground Theory Prof Coh cohomology  cocycle Of eq 49bed7e97aa3
-- statement:
--   The P2 M Ground Theory Prof Coh cohomology  cocycle Of eq 49bed7e97aa3 construction uses the P2 M Ground Theory Prof Coh cohomology  cocycle Of eq 49bed7e97aa3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/TransgressionLift.lean#L190-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/TransgressionLift.lean#L190-L199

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
variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {B : Rep.{u} k H}
  [IsDiscreteRep B]

theorem P2M_GroundTheory_ProfCoh_cohomology__cocycleOf_eq_49bed7e97aa3 (n : ℕ) (v v' : locallyConstantCochains B (n + 1))
    (hv : ((cochainsComplex B).d (n + 1) (n + 1 + 1)).hom v = 0)
    (hv' : ((cochainsComplex B).d (n + 1) (n + 1 + 1)).hom v' = 0)
    (w : locallyConstantCochains B n) (hw : ((cochainsComplex B).d n (n + 1)).hom w = v' - v) :
    (cohomologyπ B (n + 1)).hom (cocycleOf (n + 1) v' hv') =
      (cohomologyπ B (n + 1)).hom (cocycleOf (n + 1) v hv) := by sorry

alias «GroundTheory».«ProfCoh».«cohomologyπ_cocycleOf_eq» := P2M_GroundTheory_ProfCoh_cohomology__cocycleOf_eq_49bed7e97aa3

-- Prove2me | Theorems.hex_d4.hex_89.Thm_P2M_GroundTheory_ProfCoh_cohomologyULiftIntAddEquiv_cohomology___d46316e81c10
-- name    : P2M_GroundTheory_ProfCoh_cohomologyULiftIntAddEquiv_cohomology___d46316e81c10
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T09:38:52.756885+00:00
-- url     : https://prove2.me/theorems/d4899a0a-7421-5486-b196-fe02d68614b2
-- title:
--   P2 M Ground Theory Prof Coh cohomology ULift Int Add Equiv cohomology   d46316e81c10: P2 M Ground Theory Prof Coh cohomology ULift Int Add Equiv cohomology   d46316e81c10
-- statement:
--   The P2 M Ground Theory Prof Coh cohomology ULift Int Add Equiv cohomology   d46316e81c10 construction uses the P2 M Ground Theory Prof Coh cohomology ULift Int Add Equiv cohomology   d46316e81c10 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/CupSymbolBridge.lean#L167-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/CupSymbolBridge.lean#L167-L170

import Mathlib
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CupProducts
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
import Definitions.hex_f0.hex_1a.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_IntScalars
import Definitions.hex_f5.hex_fd.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolBridge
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
open CategoryTheory Limits groupCohomology
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{0} (ULift.{0} ℤ) G) [IsDiscreteRep A]

theorem P2M_GroundTheory_ProfCoh_cohomologyULiftIntAddEquiv_cohomology___d46316e81c10 {n : ℕ} (z : _root_.GroundTheory.ProfCoh.cocycles A n) :
    cohomologyULiftIntAddEquiv A n (cohomologyπ A n z) =
      cohomologyπ (uliftIntToIntRep A) n (cocyclesULiftInt A z) := by sorry

alias «GroundTheory».«ProfCoh».«cohomologyULiftIntAddEquiv_cohomologyπ'» := P2M_GroundTheory_ProfCoh_cohomologyULiftIntAddEquiv_cohomology___d46316e81c10

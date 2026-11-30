-- Prove2me | Theorems.hex_b1.hex_e5.Thm_GroundTheory_PAdicHodge_TeichLift_convAll_sum
-- name    : GroundTheory.PAdicHodge.TeichLift.convAll_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:47:18.802634+00:00
-- url     : https://prove2.me/theorems/b1e57c34-2167-5073-8bd2-ba92c270c670
-- title:
--   Teich Lift: conv All sum
-- statement:
--   The Teich Lift construction uses the conv All sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsWeightLeOfConvergesAt.lean#L42-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsWeightLeOfConvergesAt.lean#L42-L49

import Mathlib
import Definitions.hex_3b.hex_e0.Def_GroundTheory_PAdicHodge_ExtRobbaDMApprox
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_ec.hex_c7.Def_GroundTheory_PAdicHodge_ExtRobbaNewton
import Definitions.hex_01.hex_df.Def_GroundTheory_PAdicHodge_ExistsWeightLeOfConvergesAt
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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {T}

theorem GroundTheory.PAdicHodge.TeichLift.convAll_sum {ι : Type*} (s : Finset ι) (f : ι → T.B) (h : ∀ i ∈ s, T.ConvAll (f i)) :
    T.ConvAll (∑ i ∈ s, f i) := by sorry

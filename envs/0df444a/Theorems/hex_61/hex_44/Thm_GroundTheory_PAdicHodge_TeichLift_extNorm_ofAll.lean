-- Prove2me | Theorems.hex_61.hex_44.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_ofAll
-- name    : GroundTheory.PAdicHodge.TeichLift.extNorm_ofAll
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:46:19.663593+00:00
-- url     : https://prove2.me/theorems/61445c50-b5dc-5718-a656-67a1ac4c662d
-- title:
--   Teich Lift: ext Norm of All
-- statement:
--   The Teich Lift construction uses the ext Norm of All property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsWeightLeOfConvergesAt.lean#L70-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsWeightLeOfConvergesAt.lean#L70-L72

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

theorem GroundTheory.PAdicHodge.TeichLift.extNorm_ofAll {b : T.B} (hb : T.ConvAll b) {σ : Set.Ioo (0 : ℝ) 1}
    (ρ : Set.Ioc (0 : ℝ) σ) : T.extNorm σ ρ (T.ofAll b hb σ) = gaussNorm (T.coeffB b) ρ := by sorry

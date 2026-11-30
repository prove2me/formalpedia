-- Prove2me | Theorems.hex_a6.hex_dc.Thm_GroundTheory_PAdicHodge_TeichLift_gaussNorm_le_max_of_mem_Icc
-- name    : GroundTheory.PAdicHodge.TeichLift.gaussNorm_le_max_of_mem_Icc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:48:43.656395+00:00
-- url     : https://prove2.me/theorems/a6dcc310-0b71-5b30-bb05-3d3428f50c46
-- title:
--   Teich Lift: gauss Norm le max of mem Icc
-- statement:
--   The Teich Lift construction uses the gauss Norm le max of mem Icc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsWeightLeOfConvergesAt.lean#L157-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsWeightLeOfConvergesAt.lean#L157-L161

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
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}

theorem GroundTheory.PAdicHodge.TeichLift.gaussNorm_le_max_of_mem_Icc {b : T.B} {α β σ : ℝ} (hα : 0 < α) (hσ : σ ∈ Set.Icc α β)
    (hbα : ConvergesAt (T.coeffB b) α) (hbβ : ConvergesAt (T.coeffB b) β) :
    gaussNorm (T.coeffB b) σ ≤ max (gaussNorm (T.coeffB b) α) (gaussNorm (T.coeffB b) β) := by sorry

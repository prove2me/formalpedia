-- Prove2me | Theorems.hex_a1.hex_fb.Thm_GroundTheory_PAdicHodge_TeichLift_coe_teich_mul_mem_Econ
-- name    : GroundTheory.PAdicHodge.TeichLift.coe_teich_mul_mem_Econ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:33:54.941059+00:00
-- url     : https://prove2.me/theorems/a1fb808a-1a37-4d7a-be12-9c2d17bbbbd0
-- title:
--   Teich Lift: coe teich mul mem Econ
-- statement:
--   The Teich Lift construction uses the coe teich mul mem Econ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaPointDiv.lean#L188-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaPointDiv.lean#L188-L191

import Mathlib
import Definitions.hex_68.hex_b4.Def_GroundTheory_PAdicHodge_ExtRobbaPointEval
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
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
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ξ : T.int} (hξ : T.IsPrimOne ξ)
variable {ρ0 : Set.Ioo (0 : ℝ) 1}
variable (hr : T.ptRad ξ ≤ ρ0)

theorem GroundTheory.PAdicHodge.TeichLift.coe_teich_mul_mem_Econ {z : L} (hz : ‖z‖ ≤ 1) {V : Γ} (hV : V ∈ T.int) :
    algebraMap Γ T.B (T.teich z * V) ∈ T.Econ ρ0 := by sorry

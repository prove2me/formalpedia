-- Prove2me | Theorems.hex_d9.hex_1a.Thm_GroundTheory_PAdicHodge_TeichLift_step_estimate
-- name    : GroundTheory.PAdicHodge.TeichLift.step_estimate
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T05:32:24.514779+00:00
-- url     : https://prove2.me/theorems/d91a8808-a664-5c36-ac37-420e153ffc0a
-- title:
--   Teich Lift: step estimate
-- statement:
--   The Teich Lift construction uses the step estimate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaRoot.lean#L520-L663
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaRoot.lean#L520-L663

import Mathlib
import Definitions.hex_3e.hex_58.Def_GroundTheory_PAdicHodge_ExistsIsRootForallNormPowMulLe
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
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
variable {ξ : T.int} (hξ : T.IsPrimOne ξ)
variable [IsAlgClosed L] {ρ0 : Set.Ioo (0 : ℝ) 1} (hr : T.ptRad ξ < ρ0)

theorem GroundTheory.PAdicHodge.TeichLift.step_estimate {x : T.RobbaExt ρ0} (hx : x ≠ 0) (hε0 : T.ptEval hξ hr.le x ≠ 0)
    (hεN : ‖T.ptEval hξ hr.le x‖ < T.extNorm ρ0 (T.ptRadIoc hξ hr.le) x) :
    ∃ (s : L) (hs : ‖s‖ < T.ptRad ξ) (J : ℕ), 1 ≤ J ∧ (J : ℤ) ≤ T.mult x (T.ptRad ξ) ∧
      (‖s‖ / T.ptRad ξ) ^ J ≤
        ‖T.ptEval hξ hr.le x‖ / T.extNorm ρ0 (T.ptRadIoc hξ hr.le) x ∧
      ‖T.ptEval (T.isPrimOne_movePt hξ hs) ((T.ptRad_movePt hξ hs).trans_le hr.le) x‖ ≤
        ‖T.ptEval hξ hr.le x‖ * max (T.ptRad ξ) (‖s‖ / T.ptRad ξ) := by sorry

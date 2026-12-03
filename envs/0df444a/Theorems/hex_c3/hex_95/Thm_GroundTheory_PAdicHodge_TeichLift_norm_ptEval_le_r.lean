-- Prove2me | Theorems.hex_c3.hex_95.Thm_GroundTheory_PAdicHodge_TeichLift_norm_ptEval_le_r
-- name    : GroundTheory.PAdicHodge.TeichLift.norm_ptEval_le_r
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T05:32:20.885918+00:00
-- url     : https://prove2.me/theorems/c395cf3f-aaee-56f6-a0df-1c34abac024e
-- title:
--   Teich Lift: norm pt Eval le r
-- statement:
--   The Teich Lift construction uses the norm pt Eval le r property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaRoot.lean#L273-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaRoot.lean#L273-L274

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
variable {ρ0 : Set.Ioo (0 : ℝ) 1}
variable (hr : T.ptRad ξ ≤ ρ0)
variable {hξ hr}

theorem GroundTheory.PAdicHodge.TeichLift.norm_ptEval_le_r (y : T.RobbaExt ρ0) :
    ‖T.ptEval hξ hr y‖ ≤ T.extNorm ρ0 (T.ptRadIoc hξ hr) y := by sorry

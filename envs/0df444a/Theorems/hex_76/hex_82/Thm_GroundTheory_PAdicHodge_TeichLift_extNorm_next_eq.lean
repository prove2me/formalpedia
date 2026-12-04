-- Prove2me | Theorems.hex_76.hex_82.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_next_eq
-- name    : GroundTheory.PAdicHodge.TeichLift.extNorm_next_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T05:32:23.251919+00:00
-- url     : https://prove2.me/theorems/76829743-f23b-5e96-b3fc-5f6c3accee0e
-- title:
--   Teich Lift: ext Norm next eq
-- statement:
--   The Teich Lift construction uses the ext Norm next eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaRoot.lean#L293-L302
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaRoot.lean#L293-L302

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

theorem GroundTheory.PAdicHodge.TeichLift.extNorm_next_eq (y : T.RobbaExt ρ0)
    (hlt : ‖T.ptEval hξ hr y‖ < T.extNorm ρ0 (T.ptRadIoc hξ hr) y) :
    T.ptRad ξ * T.extNorm ρ0 (T.ptRadIoc hξ hr) (T.divStep hξ hr y).next =
      T.extNorm ρ0 (T.ptRadIoc hξ hr) y := by sorry

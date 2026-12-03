-- Prove2me | Theorems.hex_8c.hex_f6.Thm_GroundTheory_PAdicHodge_TeichLift_idx_mul
-- name    : GroundTheory.PAdicHodge.TeichLift.idx_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T03:59:31.600212+00:00
-- url     : https://prove2.me/theorems/8cf6166f-788b-5b6c-94b0-7cfe4c4ec793
-- title:
--   Teich Lift: idx mul
-- statement:
--   The Teich Lift construction uses the idx mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaNewton.lean#L518-L543
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaNewton.lean#L518-L543

import Mathlib
import Definitions.hex_2e.hex_1b.Def_GroundTheory_PAdicHodge_ExtRobbaComplete
import Definitions.hex_ec.hex_c7.Def_GroundTheory_PAdicHodge_ExtRobbaNewton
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
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ) {ρ : ℝ}
variable {ρ0 : Set.Ioo (0 : ℝ) 1}

theorem GroundTheory.PAdicHodge.TeichLift.idx_mul {x y : T.RobbaExt ρ0} (hx : x ≠ 0) (hy : y ≠ 0) {ρ : ℝ} (h : 0 < ρ ∧ ρ < ρ0) :
    T.lowIdx (x * y) ρ = T.lowIdx x ρ + T.lowIdx y ρ ∧
      T.highIdx (x * y) ρ = T.highIdx x ρ + T.highIdx y ρ := by sorry

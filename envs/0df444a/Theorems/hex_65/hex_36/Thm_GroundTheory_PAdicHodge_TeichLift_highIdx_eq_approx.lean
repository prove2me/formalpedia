-- Prove2me | Theorems.hex_65.hex_36.Thm_GroundTheory_PAdicHodge_TeichLift_highIdx_eq_approx
-- name    : GroundTheory.PAdicHodge.TeichLift.highIdx_eq_approx
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:38:37.054283+00:00
-- url     : https://prove2.me/theorems/6536b260-b887-4ce9-87bc-d8a026a8b185
-- title:
--   Teich Lift: high Idx eq approx
-- statement:
--   The Teich Lift construction uses the high Idx eq approx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaNewton.lean#L514-L516
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaNewton.lean#L514-L516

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

theorem GroundTheory.PAdicHodge.TeichLift.highIdx_eq_approx {x : T.RobbaExt ρ0} (hx : x ≠ 0) {ρ : ℝ} (h : 0 < ρ ∧ ρ < ρ0) :
    T.highIdx x ρ = highIndex (T.coeffB (T.approx hx h)) ρ := by sorry

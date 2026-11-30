-- Prove2me | Theorems.hex_d4.hex_af.Thm_GroundTheory_PAdicHodge_TeichLift_idx_coe
-- name    : GroundTheory.PAdicHodge.TeichLift.idx_coe
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:25:27.508094+00:00
-- url     : https://prove2.me/theorems/d4af44a2-b011-4971-9a3a-8a6653d12d2b
-- title:
--   Teich Lift: idx coe
-- statement:
--   The Teich Lift construction uses the idx coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaNewton.lean#L568-L574
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaNewton.lean#L568-L574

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

theorem GroundTheory.PAdicHodge.TeichLift.idx_coe {b : T.Econ ρ0} (hb : (b : T.RobbaExt ρ0) ≠ 0) {ρ : ℝ} (h : 0 < ρ ∧ ρ < ρ0) :
    T.lowIdx (b : T.RobbaExt ρ0) ρ = lowIndex (T.coeffB b) ρ ∧
      T.highIdx (b : T.RobbaExt ρ0) ρ = highIndex (T.coeffB b) ρ := by sorry

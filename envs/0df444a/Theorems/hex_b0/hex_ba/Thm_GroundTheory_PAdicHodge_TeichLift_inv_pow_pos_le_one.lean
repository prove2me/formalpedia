-- Prove2me | Theorems.hex_b0.hex_ba.Thm_GroundTheory_PAdicHodge_TeichLift_inv_pow_pos_le_one
-- name    : GroundTheory.PAdicHodge.TeichLift.inv_pow_pos_le_one
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T18:35:03.09456+00:00
-- url     : https://prove2.me/theorems/b0ba504a-7fab-4a8e-bc58-329e07b6958c
-- title:
--   Teich Lift: inv pow pos le one
-- statement:
--   The Teich Lift construction uses the inv pow pos le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaTeich.lean#L602-L604
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaTeich.lean#L602-L604

import Mathlib
import Definitions.hex_c2.hex_46.Def_GroundTheory_PAdicHodge_ExtRobbaTeich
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
set_option linter.style.haveILetI false
open GroundTheory GroundTheory.PAdicHodge
open Ideal
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L] [CharP L p]
  [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)

theorem GroundTheory.PAdicHodge.TeichLift.inv_pow_pos_le_one (k : ℕ) : 0 < ((p ^ k : ℕ) : ℝ)⁻¹ ∧ ((p ^ k : ℕ) : ℝ)⁻¹ ≤ 1 := by sorry

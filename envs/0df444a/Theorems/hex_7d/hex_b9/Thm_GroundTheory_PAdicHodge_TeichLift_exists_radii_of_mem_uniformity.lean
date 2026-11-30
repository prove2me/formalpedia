-- Prove2me | Theorems.hex_7d.hex_b9.Thm_GroundTheory_PAdicHodge_TeichLift_exists_radii_of_mem_uniformity
-- name    : GroundTheory.PAdicHodge.TeichLift.exists_radii_of_mem_uniformity
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T04:24:30.867734+00:00
-- url     : https://prove2.me/theorems/7db92bd8-466d-499b-a823-c210bb926143
-- title:
--   Teich Lift: exists radii of mem uniformity
-- statement:
--   The Teich Lift construction uses the exists radii of mem uniformity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaPointEval.lean#L702-L758
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaPointEval.lean#L702-L758

import Mathlib
import Definitions.hex_62.hex_bb.Def_GroundTheory_PAdicHodge_ExtRobbaUntilt
import Definitions.hex_2e.hex_1b.Def_GroundTheory_PAdicHodge_ExtRobbaComplete
import Definitions.hex_68.hex_b4.Def_GroundTheory_PAdicHodge_ExtRobbaPointEval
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
variable {ρ0 : Set.Ioo (0 : ℝ) 1} (hr : T.ptRad ξ ≤ ρ0)

theorem GroundTheory.PAdicHodge.TeichLift.exists_radii_of_mem_uniformity {W : Set (T.RobbaExt ρ0 × T.RobbaExt ρ0)}
    (hW : W ∈ uniformity (T.RobbaExt ρ0)) :
    ∃ I : Set (Set.Ioc (0 : ℝ) ρ0), I.Finite ∧ ∃ ε : Set.Ioc (0 : ℝ) ρ0 → ℝ, (∀ i, 0 < ε i) ∧
      ∀ u v : T.RobbaExt ρ0, (∀ i ∈ I, T.extNorm ρ0 i (u - v) < ε i) → (u, v) ∈ W := by sorry

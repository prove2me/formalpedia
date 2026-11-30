-- Prove2me | Theorems.hex_52.hex_ea.Thm_GroundTheory_PAdicHodge_Laurent_unique_dominant_of_lowIndex_eq_highIndex
-- name    : GroundTheory.PAdicHodge.Laurent.unique_dominant_of_lowIndex_eq_highIndex
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:45:16.521946+00:00
-- url     : https://prove2.me/theorems/52ea103b-4f13-50ce-a986-6f636df92283
-- title:
--   Laurent: unique dominant of low Index eq high Index
-- statement:
--   The Laurent construction uses the unique dominant of low Index eq high Index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaUnitApprox.lean#L23-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaUnitApprox.lean#L23-L39

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_25.hex_5a.Def_GroundTheory_PAdicHodge_RobbaUnitApprox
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
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
variable {a : ℤ → K} {ρ : ℝ}

theorem GroundTheory.PAdicHodge.Laurent.unique_dominant_of_lowIndex_eq_highIndex {α β : ℝ} (hα : 0 < α)
    (hconv : ∀ ρ ∈ Set.Icc α β, ConvergesAt a ρ) (ha : a ≠ 0)
    (h : lowIndex a α = highIndex a β) {ρ : ℝ} (hρ : ρ ∈ Set.Icc α β) :
    ∀ m, m ≠ lowIndex a α → ‖a m‖ * ρ ^ m < ‖a (lowIndex a α)‖ * ρ ^ (lowIndex a α) := by sorry

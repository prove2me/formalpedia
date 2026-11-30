-- Prove2me | Theorems.hex_bb.hex_2b.Thm_GroundTheory_PAdicHodge_Laurent_weight_lt_of_lowIndex_eq_highIndex
-- name    : GroundTheory.PAdicHodge.Laurent.weight_lt_of_lowIndex_eq_highIndex
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T03:47:08.357987+00:00
-- url     : https://prove2.me/theorems/bb2b2108-5ecc-433e-9691-296f5e8829f0
-- title:
--   Laurent: weight lt of low Index eq high Index
-- statement:
--   The Laurent construction uses the weight lt of low Index eq high Index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaClosed.lean#L278-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaClosed.lean#L278-L284

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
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
variable {a b : ℤ → K} {ρ : ℝ}

theorem GroundTheory.PAdicHodge.Laurent.weight_lt_of_lowIndex_eq_highIndex (hρ : 0 < ρ) (h : ConvergesAt a ρ) (ha : a ≠ 0)
    (he : lowIndex a ρ = highIndex a ρ) (m : ℤ) (hm : m ≠ lowIndex a ρ) :
    ‖a m‖ * ρ ^ m < ‖a (lowIndex a ρ)‖ * ρ ^ (lowIndex a ρ) := by sorry

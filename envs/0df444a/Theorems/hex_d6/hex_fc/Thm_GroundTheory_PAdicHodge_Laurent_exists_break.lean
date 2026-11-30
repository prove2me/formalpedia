-- Prove2me | Theorems.hex_d6.hex_fc.Thm_GroundTheory_PAdicHodge_Laurent_exists_break
-- name    : GroundTheory.PAdicHodge.Laurent.exists_break
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:04:18.905075+00:00
-- url     : https://prove2.me/theorems/d6fce6c0-2fe5-4534-a321-4b821e2af0c9
-- title:
--   Laurent: exists break
-- statement:
--   The Laurent construction uses the exists break property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaNewton.lean#L78-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaNewton.lean#L78-L166

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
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
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
open GroundTheory.PAdicHodge.Laurent
variable {a : ℤ → K} {α β : ℝ}

theorem GroundTheory.PAdicHodge.Laurent.exists_break (hα : 0 < α) (hαβ : α ≤ β) (hA : ConvergesAt a α) (hB : ConvergesAt a β)
    (ha : a ≠ 0) {n : ℤ} (hn1 : lowIndex a α ≤ n) (hn2 : n < highIndex a β) :
    ∃ σ ∈ Set.Icc α β, lowIndex a σ ≤ n ∧ n < highIndex a σ := by sorry

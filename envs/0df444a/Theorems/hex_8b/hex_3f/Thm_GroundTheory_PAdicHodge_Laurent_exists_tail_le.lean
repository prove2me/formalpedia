-- Prove2me | Theorems.hex_8b.hex_3f.Thm_GroundTheory_PAdicHodge_Laurent_exists_tail_le
-- name    : GroundTheory.PAdicHodge.Laurent.exists_tail_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:30:52.356508+00:00
-- url     : https://prove2.me/theorems/8b3f5d3c-d7e2-5df6-8ecb-7f99d88f1d50
-- title:
--   Laurent: exists tail le
-- statement:
--   The Laurent construction uses the exists tail le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaMittagLeffler.lean#L35-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaMittagLeffler.lean#L35-L48

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_b7.hex_1a.Def_GroundTheory_PAdicHodge_RobbaMittagLeffler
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
variable {a : ℤ → K}

theorem GroundTheory.PAdicHodge.Laurent.exists_tail_le {ρ₁ ρ₂ : ℝ} (h1 : ConvergesAt a ρ₁) (h2 : ConvergesAt a ρ₂) {ε : ℝ}
    (hε : 0 < ε) : ∃ M : ℕ, ∀ n : ℤ, (M : ℤ) < |n| → ‖a n‖ * ρ₁ ^ n ≤ ε ∧ ‖a n‖ * ρ₂ ^ n ≤ ε := by sorry

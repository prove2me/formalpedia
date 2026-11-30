-- Prove2me | Theorems.hex_5a.hex_9b.Thm_GroundTheory_PAdicHodge_Laurent_weight_le_max
-- name    : GroundTheory.PAdicHodge.Laurent.weight_le_max
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:22:38.33841+00:00
-- url     : https://prove2.me/theorems/5a9b047c-f82e-5fc9-a0cc-6eeedbb72978
-- title:
--   Laurent: weight le max
-- statement:
--   The Laurent construction uses the weight le max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaMittagLeffler.lean#L23-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaMittagLeffler.lean#L23-L33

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

theorem GroundTheory.PAdicHodge.Laurent.weight_le_max {ρ₁ ρ ρ₂ : ℝ} (h1 : 0 < ρ₁) (hle1 : ρ₁ ≤ ρ) (hle2 : ρ ≤ ρ₂) (x : K) (n : ℤ) :
    ‖x‖ * ρ ^ n ≤ max (‖x‖ * ρ₁ ^ n) (‖x‖ * ρ₂ ^ n) := by sorry

-- Prove2me | Theorems.hex_86.hex_0a.Thm_GroundTheory_PAdicHodge_Laurent_weight_interp
-- name    : GroundTheory.PAdicHodge.Laurent.weight_interp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:20:15.225963+00:00
-- url     : https://prove2.me/theorems/860ad0e8-4745-5d35-80db-dc47516274dc
-- title:
--   Laurent: weight interp
-- statement:
--   The Laurent construction uses the weight interp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaNewton.lean#L27-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaNewton.lean#L27-L34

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
variable {a b : ℤ → K} {ρ : ℝ}

theorem GroundTheory.PAdicHodge.Laurent.weight_interp {ρ₁ ρ₂ t : ℝ} (h1 : 0 < ρ₁) (h2 : 0 < ρ₂) (n : ℤ) {x : ℝ} (hx : 0 ≤ x) :
    x * (ρ₁ ^ (1 - t) * ρ₂ ^ t) ^ n = (x * ρ₁ ^ n) ^ (1 - t) * (x * ρ₂ ^ n) ^ t := by sorry

-- Prove2me | Theorems.hex_4a.hex_f6.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_tail_le
-- name    : GroundTheory.PAdicHodge.Laurent.gaussNorm_tail_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:33:06.011683+00:00
-- url     : https://prove2.me/theorems/4af64794-5efd-58ea-9bdf-a7c6f9404fd5
-- title:
--   Laurent: gauss Norm tail le
-- statement:
--   The Laurent construction uses the gauss Norm tail le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaMittagLeffler.lean#L50-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaMittagLeffler.lean#L50-L61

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

theorem GroundTheory.PAdicHodge.Laurent.gaussNorm_tail_le {ρ : ℝ} (hρ : 0 < ρ) {M : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ n : ℤ, (M : ℤ) < |n| → ‖a n‖ * ρ ^ n ≤ ε) :
    gaussNorm (a - trunc a (Set.Icc (-(M : ℤ)) M)) ρ ≤ ε := by sorry

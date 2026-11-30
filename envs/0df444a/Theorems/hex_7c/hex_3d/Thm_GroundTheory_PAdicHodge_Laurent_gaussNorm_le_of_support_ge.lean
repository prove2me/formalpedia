-- Prove2me | Theorems.hex_7c.hex_3d.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_le_of_support_ge
-- name    : GroundTheory.PAdicHodge.Laurent.gaussNorm_le_of_support_ge
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:19:54.890801+00:00
-- url     : https://prove2.me/theorems/7c3d0df0-ed47-5a6d-8e4c-d1622224743b
-- title:
--   Laurent: gauss Norm le of support ge
-- statement:
--   The Laurent construction uses the gauss Norm le of support ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaClosed.lean#L80-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaClosed.lean#L80-L84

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

theorem GroundTheory.PAdicHodge.Laurent.gaussNorm_le_of_support_ge {N : ℤ} (hsupp : ∀ n, n < N → a n = 0)
    (h : ConvergesAt a ρ) {ρ' : ℝ} (hρ' : 0 < ρ') (hle : ρ' ≤ ρ) :
    gaussNorm a ρ' ≤ gaussNorm a ρ * (ρ' / ρ) ^ N := by sorry

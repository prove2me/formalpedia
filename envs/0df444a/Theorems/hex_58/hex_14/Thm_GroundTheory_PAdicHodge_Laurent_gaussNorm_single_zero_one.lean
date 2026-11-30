-- Prove2me | Theorems.hex_58.hex_14.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_single_zero_one
-- name    : GroundTheory.PAdicHodge.Laurent.gaussNorm_single_zero_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:20:02.023421+00:00
-- url     : https://prove2.me/theorems/58143858-e803-5161-b9aa-0c5dc2658e6b
-- title:
--   Laurent: gauss Norm single zero one
-- statement:
--   The Laurent construction uses the gauss Norm single zero one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/HighIndexSingleZeroOne.lean#L269-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/HighIndexSingleZeroOne.lean#L269-L275

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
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
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {K}
open GroundTheory.PAdicHodge.Laurent

theorem GroundTheory.PAdicHodge.Laurent.gaussNorm_single_zero_one {ρ : ℝ} (hρ : 0 < ρ) :
    gaussNorm (Pi.single 0 (1 : K)) ρ = 1 := by sorry

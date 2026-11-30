-- Prove2me | Theorems.hex_8e.hex_78.Thm_GroundTheory_PAdicHodge_Laurent_domSet_single_zero_one
-- name    : GroundTheory.PAdicHodge.Laurent.domSet_single_zero_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:17:22.411356+00:00
-- url     : https://prove2.me/theorems/8e784b38-939e-5a5d-808b-e3c3e71d3c01
-- title:
--   Laurent: dom Set single zero one
-- statement:
--   The Laurent construction uses the dom Set single zero one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/HighIndexSingleZeroOne.lean#L277-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/HighIndexSingleZeroOne.lean#L277-L283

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

theorem GroundTheory.PAdicHodge.Laurent.domSet_single_zero_one {ρ : ℝ} (hρ : 0 < ρ) :
    domSet (Pi.single 0 (1 : K)) ρ = {0} := by sorry

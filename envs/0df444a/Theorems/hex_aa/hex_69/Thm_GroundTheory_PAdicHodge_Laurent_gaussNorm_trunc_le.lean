-- Prove2me | Theorems.hex_aa.hex_69.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_trunc_le
-- name    : GroundTheory.PAdicHodge.Laurent.gaussNorm_trunc_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:17:46.081083+00:00
-- url     : https://prove2.me/theorems/aa69a8b7-be46-5fd4-aaaf-038b2bfed1a9
-- title:
--   Laurent: gauss Norm trunc le
-- statement:
--   The Laurent construction uses the gauss Norm trunc le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaClosed.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaClosed.lean#L33-L36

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

theorem GroundTheory.PAdicHodge.Laurent.gaussNorm_trunc_le (hρ : 0 < ρ) (h : ConvergesAt a ρ) (s : Set ℤ) :
    gaussNorm (trunc a s) ρ ≤ gaussNorm a ρ := by sorry

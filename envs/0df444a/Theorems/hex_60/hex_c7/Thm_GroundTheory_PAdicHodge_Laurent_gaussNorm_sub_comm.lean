-- Prove2me | Theorems.hex_60.hex_c7.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_sub_comm
-- name    : GroundTheory.PAdicHodge.Laurent.gaussNorm_sub_comm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:12:24.647897+00:00
-- url     : https://prove2.me/theorems/60c7d21c-2ee0-4bd8-be8b-0a91db751a4d
-- title:
--   Laurent: gauss Norm sub comm
-- statement:
--   The Laurent construction uses the gauss Norm sub comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaClosed.lean#L96-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaClosed.lean#L96-L97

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

theorem GroundTheory.PAdicHodge.Laurent.gaussNorm_sub_comm (a b : ℤ → K) (ρ : ℝ) : gaussNorm (a - b) ρ = gaussNorm (b - a) ρ := by sorry

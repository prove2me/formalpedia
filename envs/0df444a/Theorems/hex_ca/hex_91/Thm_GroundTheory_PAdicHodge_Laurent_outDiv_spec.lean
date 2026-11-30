-- Prove2me | Theorems.hex_ca.hex_91.Thm_GroundTheory_PAdicHodge_Laurent_outDiv_spec
-- name    : GroundTheory.PAdicHodge.Laurent.outDiv_spec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:22:05.818793+00:00
-- url     : https://prove2.me/theorems/ca915894-d36c-530e-baae-da7af697a182
-- title:
--   Laurent: out Div spec
-- statement:
--   The Laurent construction uses the out Div spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaDivision.lean#L134-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaDivision.lean#L134-L151

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_84.hex_ea.Def_GroundTheory_PAdicHodge_RobbaDivision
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
open Filter Topology
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
variable {P : ℤ → K} {L H : ℤ}

theorem GroundTheory.PAdicHodge.Laurent.outDiv_spec (hs : ∀ n, n < L ∨ H < n → P n = 0) (hPH : P H ≠ 0) (k : ℕ) :
    cmul (outDiv P H k).1 P + (outDiv P H k).2 = Pi.single (H + k) 1 := by sorry

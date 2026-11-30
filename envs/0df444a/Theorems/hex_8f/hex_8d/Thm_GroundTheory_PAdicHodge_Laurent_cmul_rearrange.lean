-- Prove2me | Theorems.hex_8f.hex_8d.Thm_GroundTheory_PAdicHodge_Laurent_cmul_rearrange
-- name    : GroundTheory.PAdicHodge.Laurent.cmul_rearrange
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:24:46.126068+00:00
-- url     : https://prove2.me/theorems/8f8d20bb-a544-554a-84a7-9f99a6006941
-- title:
--   Laurent: cmul rearrange
-- statement:
--   The Laurent construction uses the cmul rearrange property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaClosed.lean#L246-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaClosed.lean#L246-L250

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

theorem GroundTheory.PAdicHodge.Laurent.cmul_rearrange (hρ : 0 < ρ) {A B C W : ℤ → K} (hA : ConvergesAt A ρ)
    (hB : ConvergesAt B ρ) (hC : ConvergesAt C ρ) (hW : ConvergesAt W ρ) :
    cmul (cmul A B) (cmul C W) = cmul (cmul A C) (cmul B W) := by sorry

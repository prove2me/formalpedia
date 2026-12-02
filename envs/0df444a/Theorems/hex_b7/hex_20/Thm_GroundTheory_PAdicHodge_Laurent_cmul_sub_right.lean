-- Prove2me | Theorems.hex_b7.hex_20.Thm_GroundTheory_PAdicHodge_Laurent_cmul_sub_right
-- name    : GroundTheory.PAdicHodge.Laurent.cmul_sub_right
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T09:40:13.215297+00:00
-- url     : https://prove2.me/theorems/b7203124-8206-5e14-bbb4-00e7e80ceb5c
-- title:
--   Laurent: cmul sub right
-- statement:
--   The Laurent construction uses the cmul sub right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaDivisor.lean#L214-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaDivisor.lean#L214-L217

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_25.hex_5a.Def_GroundTheory_PAdicHodge_RobbaUnitApprox
import Definitions.hex_b7.hex_1a.Def_GroundTheory_PAdicHodge_RobbaMittagLeffler
import Definitions.hex_be.hex_44.Def_GroundTheory_PAdicHodge_RobbaDivisor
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
variable {a b : ℤ → K} {r s : ℝ}

theorem GroundTheory.PAdicHodge.Laurent.cmul_sub_right {ρ : ℝ} (hρ : 0 < ρ) {x y z : ℤ → K} (hx : ConvergesAt x ρ)
    (hy : ConvergesAt y ρ) (hz : ConvergesAt z ρ) :
    Laurent.cmul x (y - z) = Laurent.cmul x y - Laurent.cmul x z := by sorry

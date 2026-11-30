-- Prove2me | Theorems.hex_ad.hex_d5.Thm_GroundTheory_PAdicHodge_Robba_isUnit_iff_mem_bounded
-- name    : GroundTheory.PAdicHodge.Robba.isUnit_iff_mem_bounded
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:48:53.059759+00:00
-- url     : https://prove2.me/theorems/add5443e-414d-5121-9d26-d921ebf96e05
-- title:
--   Robba: is Unit iff mem bounded
-- statement:
--   The Robba construction uses the is Unit iff mem bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaBounded.lean#L303-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaBounded.lean#L303-L306

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_c3.hex_4b.Def_GroundTheory_PAdicHodge_PerfectoidField
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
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
open GroundTheory.PAdicHodge.Robba
variable [IsDiscreteValuationRing (normInteger K)]

theorem GroundTheory.PAdicHodge.Robba.isUnit_iff_mem_bounded {f : Robba K} : IsUnit f ↔ f ∈ bounded K ∧ f ≠ 0 := by sorry

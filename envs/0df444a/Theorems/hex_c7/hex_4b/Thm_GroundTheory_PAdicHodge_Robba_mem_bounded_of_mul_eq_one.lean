-- Prove2me | Theorems.hex_c7.hex_4b.Thm_GroundTheory_PAdicHodge_Robba_mem_bounded_of_mul_eq_one
-- name    : GroundTheory.PAdicHodge.Robba.mem_bounded_of_mul_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:10:47.866865+00:00
-- url     : https://prove2.me/theorems/c74b11bf-6b68-4112-bf43-6c10d0fe6231
-- title:
--   Robba: mem bounded of mul eq one
-- statement:
--   The Robba construction uses the mem bounded of mul eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/HighIndexSingleZeroOne.lean#L325-L380
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/HighIndexSingleZeroOne.lean#L325-L380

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
open GroundTheory.PAdicHodge.Robba

theorem GroundTheory.PAdicHodge.Robba.mem_bounded_of_mul_eq_one {f g : Robba K} (h : f * g = 1) : f ∈ bounded K := by sorry

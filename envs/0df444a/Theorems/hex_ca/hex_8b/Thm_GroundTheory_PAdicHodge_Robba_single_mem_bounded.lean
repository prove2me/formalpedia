-- Prove2me | Theorems.hex_ca.hex_8b.Thm_GroundTheory_PAdicHodge_Robba_single_mem_bounded
-- name    : GroundTheory.PAdicHodge.Robba.single_mem_bounded
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:48:14.013786+00:00
-- url     : https://prove2.me/theorems/ca8b89b9-15c1-4f7b-8a7c-8874a17d956c
-- title:
--   Robba: single mem bounded
-- statement:
--   The Robba construction uses the single mem bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/HighIndexSingleZeroOne.lean#L442-L446
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/HighIndexSingleZeroOne.lean#L442-L446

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

theorem GroundTheory.PAdicHodge.Robba.single_mem_bounded (k : ℤ) (c : K) : single k c ∈ bounded K := by sorry

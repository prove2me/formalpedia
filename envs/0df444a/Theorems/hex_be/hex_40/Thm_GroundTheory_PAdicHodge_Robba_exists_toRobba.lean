-- Prove2me | Theorems.hex_be.hex_40.Thm_GroundTheory_PAdicHodge_Robba_exists_toRobba
-- name    : GroundTheory.PAdicHodge.Robba.exists_toRobba
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:48:06.66831+00:00
-- url     : https://prove2.me/theorems/be406d89-77bc-5dad-908f-df733e8bf312
-- title:
--   Robba: exists to Robba
-- statement:
--   The Robba construction uses the exists to Robba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/HighIndexSingleZeroOne.lean#L260-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/HighIndexSingleZeroOne.lean#L260-L263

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

theorem GroundTheory.PAdicHodge.Robba.exists_toRobba (f : Robba K) : ∃ (r : ℝ) (_ : Fact (r < 1)) (g : AnnulusRing.halfOpen K r),
    AnnulusRing.toRobba g = f := by sorry

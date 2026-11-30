-- Prove2me | Theorems.hex_9f.hex_a2.Thm_PositivityTheory_CompleteLocalMinorRing_Minor_mem_max_iff
-- name    : PositivityTheory.CompleteLocalMinorRing.Minor.mem_max_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:10:34.114825+00:00
-- url     : https://prove2.me/theorems/9fa2df83-987c-5383-b2c4-977c202c5bf1
-- title:
--   Minor: mem max iff
-- statement:
--   The Minor construction uses the mem max iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AdicCompleteSpans/MinorC.lean#L57-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AdicCompleteSpans/MinorC.lean#L57-L60

import Mathlib
import Definitions.hex_dd.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesVecReduceModUMulVec
import Definitions.hex_b4.hex_1b.Def_Development_WeilBound_CoreStatements_AdicCompleteSpans_MinorC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.CompleteLocalMinorRing PositivityTheory.CompleteLocalMinorRing.Minor
open PowerSeries GlobalTheory.BK Filter Topology
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K]
omit [IsUltrametricDist K]

theorem PositivityTheory.CompleteLocalMinorRing.Minor.mem_max_iff [IsLocalRing O] {x : O} :
    x ∈ IsLocalRing.maximalIdeal O ↔ ‖algebraMap O K x‖ < 1 := by sorry

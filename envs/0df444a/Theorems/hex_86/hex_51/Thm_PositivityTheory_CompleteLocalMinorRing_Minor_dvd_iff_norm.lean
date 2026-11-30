-- Prove2me | Theorems.hex_86.hex_51.Thm_PositivityTheory_CompleteLocalMinorRing_Minor_dvd_iff_norm
-- name    : PositivityTheory.CompleteLocalMinorRing.Minor.dvd_iff_norm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:10:42.722591+00:00
-- url     : https://prove2.me/theorems/86516d1a-6236-4cce-be02-dbe1bfe8db97
-- title:
--   Minor: dvd iff norm
-- statement:
--   The Minor construction uses the dvd iff norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AdicCompleteSpans/MinorC.lean#L14-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AdicCompleteSpans/MinorC.lean#L14-L25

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

theorem PositivityTheory.CompleteLocalMinorRing.Minor.dvd_iff_norm {x y : O} (hy : algebraMap O K y ≠ 0) :
    y ∣ x ↔ ‖algebraMap O K x‖ ≤ ‖algebraMap O K y‖ := by sorry

-- Prove2me | Theorems.hex_a7.hex_0d.Thm_GlobalTheory_MomN_pullCLM_norm_le
-- name    : GlobalTheory.MomN.pullCLM_norm_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:59:56.389834+00:00
-- url     : https://prove2.me/theorems/a70d6195-0065-56aa-bf9d-1b8a9841f540
-- title:
--   Mom N: pull CLM norm le
-- statement:
--   The Mom N construction uses the pull CLM norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/JetsAreBoundedMeasureMomentsPadicIntMatrixChange.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/JetsAreBoundedMeasureMomentsPadicIntMatrixChange.lean#L31-L33

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_e2.hex_da.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_JetsAreBoundedMeasureMomentsPadicIntMatrixChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne GlobalTheory.MomN PowerSeries
open scoped ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.MomN

theorem GlobalTheory.MomN.pullCLM_norm_le {q : ℕ} [Fact q.Prime] {X Y : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y]
    [CompactSpace Y] (A : C(X, Y)) : ‖(pullCLM (q := q) A)‖ ≤ 1 := by sorry

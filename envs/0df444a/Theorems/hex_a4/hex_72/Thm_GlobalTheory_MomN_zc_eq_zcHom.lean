-- Prove2me | Theorems.hex_a4.hex_72.Thm_GlobalTheory_MomN_zc_eq_zcHom
-- name    : GlobalTheory.MomN.zc_eq_zcHom
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:00:15.057792+00:00
-- url     : https://prove2.me/theorems/a472c4d5-29dc-4cd5-b018-6cd4d3a47e14
-- title:
--   Mom N: zc eq zc Hom
-- statement:
--   The Mom N construction uses the zc eq zc Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/JetsAreBoundedMeasureMomentsPadicIntMatrixChange.lean#L13-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/JetsAreBoundedMeasureMomentsPadicIntMatrixChange.lean#L13-L13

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

theorem GlobalTheory.MomN.zc_eq_zcHom {q : ℕ} [Fact q.Prime] (x : ℤ_[q]) : zc x = zcHom q x := by sorry

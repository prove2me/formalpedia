-- Prove2me | Theorems.hex_4f.hex_1c.Thm_GlobalTheory_Hk_sqrt_le_short_main
-- name    : GlobalTheory.Hk.sqrt_le_short_main
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:04:35.82987+00:00
-- url     : https://prove2.me/theorems/4f1cdff0-d7d5-5287-8203-86f16da1e7cd
-- title:
--   Hk: sqrt le short main
-- statement:
--   The Hk construction uses the sqrt le short main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormPrimesImagQuadShortIntervalLowerBound.lean#L49-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormPrimesImagQuadShortIntervalLowerBound.lean#L49-L96

import Mathlib
import Definitions.hex_40.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LamIdealOfNotPrimePow
import Definitions.hex_8b.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TrivialClassShortIntervalStatement
import Definitions.hex_19.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLFamRayStatement
import Definitions.hex_cf.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormPrimesImagQuadShortIntervalLowerBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex ArithmeticFunction MeasureTheory Filter Topology NumberField GlobalTheory.Hk GlobalTheory.Mem
open scoped Classical
open GlobalTheory GlobalTheory.Hk

theorem GlobalTheory.Hk.sqrt_le_short_main {A K c B X h : ℝ} (hA : 0 < A) (hK : 0 < K) (hc : 0 < c)
    (hcT : c ≤ 1 / (2 * (1 + A) + 2 + K)) (hB : 4 ≤ B) (hX : 1 ≤ X)
    (hBX : Real.log B ≤ c * Real.sqrt (Real.log X))
    (hh : Real.exp (-c * Real.sqrt (Real.log X)) ≤ h) :
    1 ≤ Real.log X ∧ K * Real.sqrt X ≤ h * X / B ^ A := by sorry

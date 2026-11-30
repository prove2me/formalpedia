-- Prove2me | Theorems.hex_6f.hex_9d.Thm_GlobalTheory_IwConst_Shear_volume_sheared_balls
-- name    : GlobalTheory.IwConst.Shear.volume_sheared_balls
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:04:50.317385+00:00
-- url     : https://prove2.me/theorems/6f9db85a-4f9f-5e40-aea4-9e4736dd6016
-- title:
--   Shear: volume sheared balls
-- statement:
--   The Shear construction uses the volume sheared balls property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/VolumeShearedBalls.lean#L84-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/VolumeShearedBalls.lean#L84-L111

import Mathlib
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Definitions.hex_2d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolumeShearedBalls
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.IwConst
noncomputable section
open GlobalTheory GlobalTheory.IwConst GlobalTheory.IwConst.Shear

theorem GlobalTheory.IwConst.Shear.volume_sheared_balls (a b c : ℕ) (ι : (Fin c → ℝ) →ₗ[ℝ] (Fin b → ℝ)) :
    volume {v : (Fin a → ℝ) × (Fin b → ℝ) × ((Fin a → ℝ) × (Fin c → ℝ)) |
      ∑ i, (v.1 i + v.2.2.1 i / Real.sqrt 2) ^ 2 + ∑ i, (v.2.1 i + ι v.2.2.2 i) ^ 2 +
        ∑ i, v.2.2.1 i ^ 2 / 2 ≤ 1 ∧ ∑ i, v.2.2.2 i ^ 2 ≤ 1} =
      ENNReal.ofReal ((2 : ℝ) ^ ((a : ℝ) / 2)) * ballVol (2 * a + b) * ballVol c := by sorry

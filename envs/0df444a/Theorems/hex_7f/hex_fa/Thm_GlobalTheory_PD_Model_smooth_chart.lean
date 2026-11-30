-- Prove2me | Theorems.hex_7f.hex_fa.Thm_GlobalTheory_PD_Model_smooth_chart
-- name    : GlobalTheory.PD.Model.smooth_chart
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:49:56.384722+00:00
-- url     : https://prove2.me/theorems/7ffa2bd4-7e63-55ed-8a0c-022292a3b985
-- title:
--   Model: smooth chart
-- statement:
--   The Model construction uses the smooth chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsFracOfAdjoinEqTop.lean#L222-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsFracOfAdjoinEqTop.lean#L222-L224

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_5a.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFracOfAdjoinEqTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PD GlobalTheory.PD.Model
open GlobalTheory.PD
variable (k : Type) [Field k] (d : ℕ)
variable (k : Type) [Field k] {F : Type} [Field F] [Algebra k F] {d : ℕ} (x : Fin (d + 1) → F)

theorem GlobalTheory.PD.Model.smooth_chart (hP : IsPd k x) (i : Fin (d + 1)) : Algebra.Smooth k (rA k x {i}) := by sorry

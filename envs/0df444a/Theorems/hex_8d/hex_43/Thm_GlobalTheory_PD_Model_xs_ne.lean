-- Prove2me | Theorems.hex_8d.hex_43.Thm_GlobalTheory_PD_Model_xs_ne
-- name    : GlobalTheory.PD.Model.xs_ne
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:49:27.841924+00:00
-- url     : https://prove2.me/theorems/8d4390fc-358c-5e72-9a2b-a5104b7201f9
-- title:
--   Model: xs ne
-- statement:
--   The Model construction uses the xs ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsFracOfAdjoinEqTop.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsFracOfAdjoinEqTop.lean#L18-L23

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

theorem GlobalTheory.PD.Model.xs_ne (i : Fin (d + 1)) : xs k d i ≠ 0 := by sorry

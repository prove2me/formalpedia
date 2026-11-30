-- Prove2me | Theorems.hex_b6.hex_5d.Thm_GlobalTheory_ConvSer_nMul_zero
-- name    : GlobalTheory.ConvSer.nMul_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:47:30.01363+00:00
-- url     : https://prove2.me/theorems/b65dbd08-f62e-4aec-af5e-84a240fd2735
-- title:
--   Conv Ser: n Mul zero
-- statement:
--   The Conv Ser construction uses the n Mul zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Jets/PowerSeriesHasSumAt.lean#L58-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Jets/PowerSeriesHasSumAt.lean#L58-L58

import Mathlib
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConvSer

theorem GlobalTheory.ConvSer.nMul_zero {R : Type*} [CommRing R] (F : FormalGroup R) : nMul F 0 = 0 := by sorry

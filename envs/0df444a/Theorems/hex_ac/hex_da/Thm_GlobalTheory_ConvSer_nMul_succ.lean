-- Prove2me | Theorems.hex_ac.hex_da.Thm_GlobalTheory_ConvSer_nMul_succ
-- name    : GlobalTheory.ConvSer.nMul_succ
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:47:32.063522+00:00
-- url     : https://prove2.me/theorems/acda0a3f-e5ad-46a9-bdf5-8f423fec25b7
-- title:
--   Conv Ser: n Mul succ
-- statement:
--   The Conv Ser construction uses the n Mul succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Jets/PowerSeriesHasSumAt.lean#L60-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Jets/PowerSeriesHasSumAt.lean#L60-L62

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

theorem GlobalTheory.ConvSer.nMul_succ {R : Type*} [CommRing R] (F : FormalGroup R) (n : ℕ) :
    nMul F (n + 1) = MvPowerSeries.subst
      (![nMul F n, PowerSeries.X] : Fin 2 → MvPowerSeries Unit R) F.toPowerSeries := by sorry

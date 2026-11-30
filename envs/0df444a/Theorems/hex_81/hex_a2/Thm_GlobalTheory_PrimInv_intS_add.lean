-- Prove2me | Theorems.hex_81.hex_a2.Thm_GlobalTheory_PrimInv_intS_add
-- name    : GlobalTheory.PrimInv.intS_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:02:16.212566+00:00
-- url     : https://prove2.me/theorems/81a2291f-a7d7-5944-9e15-6b85cd345d21
-- title:
--   Prim Inv: int S add
-- statement:
--   The Prim Inv construction uses the int S add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrimitiveHahnSeriesInvertibleModPrimePow.lean#L32-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrimitiveHahnSeriesInvertibleModPrimePow.lean#L32-L33

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_6d.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationSubringNonunitsPowModEqZeroStatement
import Definitions.hex_30.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveHahnSeriesInvertibleModPrimePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.PrimInv
variable {Ω : Type} [Field Ω]
variable {A : ValuationSubring Ω}

theorem GlobalTheory.PrimInv.intS_add {Y Z : HahnSeries ℚ Ω} (hY : IntS A Y) (hZ : IntS A Z) : IntS A (Y + Z) := by sorry

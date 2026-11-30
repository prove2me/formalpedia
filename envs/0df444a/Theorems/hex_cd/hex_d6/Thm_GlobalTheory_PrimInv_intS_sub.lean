-- Prove2me | Theorems.hex_cd.hex_d6.Thm_GlobalTheory_PrimInv_intS_sub
-- name    : GlobalTheory.PrimInv.intS_sub
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:02:26.6385+00:00
-- url     : https://prove2.me/theorems/cdd6ae1c-722a-5480-ab18-cd7990c35c86
-- title:
--   Prim Inv: int S sub
-- statement:
--   The Prim Inv construction uses the int S sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrimitiveHahnSeriesInvertibleModPrimePow.lean#L38-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrimitiveHahnSeriesInvertibleModPrimePow.lean#L38-L39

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

theorem GlobalTheory.PrimInv.intS_sub {Y Z : HahnSeries ℚ Ω} (hY : IntS A Y) (hZ : IntS A Z) : IntS A (Y - Z) := by sorry

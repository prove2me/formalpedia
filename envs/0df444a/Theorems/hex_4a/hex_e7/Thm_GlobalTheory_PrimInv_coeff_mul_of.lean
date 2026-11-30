-- Prove2me | Theorems.hex_4a.hex_e7.Thm_GlobalTheory_PrimInv_coeff_mul_of
-- name    : GlobalTheory.PrimInv.coeff_mul_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:57:56.782058+00:00
-- url     : https://prove2.me/theorems/4ae774c3-e765-45b6-baa8-5a9f5f94ab1f
-- title:
--   Prim Inv: coeff mul of
-- statement:
--   The Prim Inv construction uses the coeff mul of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrimitiveHahnSeriesInvertibleModPrimePow.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrimitiveHahnSeriesInvertibleModPrimePow.lean#L20-L24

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

theorem GlobalTheory.PrimInv.coeff_mul_of (Y Z : HahnSeries ℚ Ω) (p q s : Ω → Prop) (h0 : s 0)
    (hadd : ∀ a b, s a → s b → s (a + b)) (hY : ∀ r, p (Y.coeff r)) (hZ : ∀ r, q (Z.coeff r))
    (hm : ∀ a b, p a → q b → s (a * b)) (r : ℚ) : s ((Y * Z).coeff r) := by sorry

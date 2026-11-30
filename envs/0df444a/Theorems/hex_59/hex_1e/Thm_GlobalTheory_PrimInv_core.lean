-- Prove2me | Theorems.hex_59.hex_1e.Thm_GlobalTheory_PrimInv_core
-- name    : GlobalTheory.PrimInv.core
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:02:29.324171+00:00
-- url     : https://prove2.me/theorems/591e1539-6fc2-4065-825d-af098b7f887e
-- title:
--   Prim Inv: core
-- statement:
--   The Prim Inv construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrimitiveHahnSeriesInvertibleModPrimePow.lean#L171-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrimitiveHahnSeriesInvertibleModPrimePow.lean#L171-L303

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

theorem GlobalTheory.PrimInv.core (A : ValuationSubring Ω) (c : Ω) (hnil : ∀ x ∈ A.nonunits, ∃ k : ℕ, ∃ z ∈ A, x ^ k = c * z)
    (L : ℕ) (hL : 0 < L) (P : HahnSeries ℚ Ω) (hP : Prim A P) (hPL : LatS L P) (n : ℕ) :
    ∃ Q : HahnSeries ℚ Ω, IntS A Q ∧ LatS L Q ∧ DivS A (c ^ n) (Q * P - 1) := by sorry

-- Prove2me | Theorems.hex_52.hex_3a.Thm_GlobalTheory_primCan_mul_dvd
-- name    : GlobalTheory.primCan_mul_dvd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:49:32.521615+00:00
-- url     : https://prove2.me/theorems/523a1efa-6d86-48e9-844f-2b322271291c
-- title:
--   Global Theory: prim Can mul dvd
-- statement:
--   The Global Theory construction uses the prim Can mul dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrimitiveHahnSeriesNotZeroDivisorModPrimePow.lean#L10-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrimitiveHahnSeriesNotZeroDivisorModPrimePow.lean#L10-L21

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_c0.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveHahnSeriesInvertibleModPrimePowStatement
import Definitions.hex_44.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveHahnSeriesNotZeroDivisorModPrimePow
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
open GlobalTheory

theorem GlobalTheory.primCan_mul_dvd {Ω : Type} [Field Ω] (A : ValuationSubring Ω) (c : Ω) (a b : HahnSeries ℚ Ω)
    (ha : ∀ r, a.coeff r ∈ A) (hb : ∀ r, ∃ z ∈ A, b.coeff r = c * z) :
    ∀ r, ∃ z ∈ A, (a * b).coeff r = c * z := by sorry

-- Prove2me | Theorems.hex_52.hex_74.Thm_GlobalTheory_T_hahnSeriesQDerivative_substUpperTriangular
-- name    : GlobalTheory.T.hahnSeriesQDerivative_substUpperTriangular
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:04:03.38655+00:00
-- url     : https://prove2.me/theorems/5274786f-f0b8-4d56-ad35-6e7018cb8a4c
-- title:
--   T: hahn Series QDerivative subst Upper Triangular
-- statement:
--   The T construction uses the hahn Series QDerivative subst Upper Triangular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HahnSeriesQDerivativeSubstUpperTriangularStatement.lean#L6-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HahnSeriesQDerivativeSubstUpperTriangularStatement.lean#L6-L8

import Mathlib
import Definitions.hex_73.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HahnSeriesQDerivativeSubstUpperTriangular
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_bb.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HahnSeriesQDerivativeSubstUpperTriangularStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hahnSeriesQDerivative_substUpperTriangular : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] (ε : Ω →+* ℂ) (a b d : ℚ), 0 < a / d → ∀ φ : HahnSeries ℚ Ω,
  qD (sub ε a b d φ) = HahnSeries.C (algebraMap ℚ Ω (a / d)) * sub ε a b d (qD φ) := by sorry

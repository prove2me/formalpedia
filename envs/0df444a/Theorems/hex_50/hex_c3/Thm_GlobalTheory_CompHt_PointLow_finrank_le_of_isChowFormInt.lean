-- Prove2me | Theorems.hex_50.hex_c3.Thm_GlobalTheory_CompHt_PointLow_finrank_le_of_isChowFormInt
-- name    : GlobalTheory.CompHt.PointLow.finrank_le_of_isChowFormInt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:55:23.228086+00:00
-- url     : https://prove2.me/theorems/50c3cd5e-4511-586e-b5ad-54d0344b315e
-- title:
--   Point Low: finrank le of is Chow Form Int
-- statement:
--   The Point Low construction uses the finrank le of is Chow Form Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FieldDegreeLeChowFormDegreeAlgebraicPoint.lean#L38-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FieldDegreeLeChowFormDegreeAlgebraicPoint.lean#L38-L164

import Mathlib
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_a3.hex_30.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsAlgebraicIndependentGenericPoint
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjPointIdealMemProjComponentsOfIsProjPureDim
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFormDegreeLeHilbertDegreeEvalNeZero
import Definitions.hex_ed.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ForallAevalLineVanishingIdealIff
import Definitions.hex_ab.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FieldDegreeLeChowFormDegreeAlgebraicPoint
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
open MvPolynomial GlobalTheory.ChowHt GlobalTheory.CompHt
open GlobalTheory GlobalTheory.CompHt GlobalTheory.CompHt.PointLow
set_option autoImplicit false
open MvPolynomial

theorem GlobalTheory.CompHt.PointLow.finrank_le_of_isChowFormInt : ∀ (K : Type) [Field K] [CharZero K] (N δ : ℕ) (y : Fin N → AlgebraicClosure K)
    (j : Fin N) (f : MvPolynomial (Fin (0 + 1) × Fin N) K), y j = 1 → _root_.GlobalTheory.ChowHt.IsChowFormInt (_root_.GlobalTheory.CompHt.coneIdeal K y) 0 δ f →
    Module.finrank K (IntermediateField.adjoin K (Set.range y)) ≤ δ := by sorry

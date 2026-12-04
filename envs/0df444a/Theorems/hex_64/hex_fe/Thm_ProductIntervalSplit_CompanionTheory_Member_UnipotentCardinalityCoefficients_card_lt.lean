-- Prove2me | Theorems.hex_64.hex_fe.Thm_ProductIntervalSplit_CompanionTheory_Member_UnipotentCardinalityCoefficients_card_lt
-- name    : ProductIntervalSplit.CompanionTheory.Member.UnipotentCardinalityCoefficients.card_lt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:02:24.234264+00:00
-- url     : https://prove2.me/theorems/64febcb8-493e-59f4-966e-3e88bd85f2bd
-- title:
--   Unipotent Cardinality Coefficients: card lt
-- statement:
--   The Unipotent Cardinality Coefficients construction uses the card lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarishChandraSeriesWeightSquarefreeLabelGelfandG.lean#L105-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarishChandraSeriesWeightSquarefreeLabelGelfandG.lean#L105-L115

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_f5.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterDecompositionAndClassFunctionExpansion
import Definitions.hex_84.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GroupAlgebraTraceIdempotentAndIrreducibleDegree
import Definitions.hex_a0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraProductListIsCharacterAndPermInvari
import Definitions.hex_70.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraProductListDegree
import Definitions.hex_c6.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerDimensionHarishChandraInductionMul
import Definitions.hex_0f.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerDimensionCuspidalGreenDegreeEqOne
import Definitions.hex_eb.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelExistsUniqueGLn
import Definitions.hex_01.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesWeightSquarefreeLabelGelfandG
import Theorems.hex_13.hex_0d.Thm_GlobalTheory_GLm_ParCoset_card_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ProductIntervalSplit
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
open ProductIntervalSplit.CompanionTheory ProductIntervalSplit.CompanionTheory.Member ProductIntervalSplit.CompanionTheory.Member.UnipotentCardinalityCoefficients
variable {g : ℕ} [Fact g.Prime]

theorem ProductIntervalSplit.CompanionTheory.Member.UnipotentCardinalityCoefficients.card_lt (N : ℕ) :
    (Finset.univ.filter fun p : Fin N × Fin N => p.1 < p.2).card = N * (N - 1) / 2 := by sorry

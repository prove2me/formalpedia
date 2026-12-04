-- Prove2me | Theorems.hex_a4.hex_cb.Thm_GlobalTheory_WeberSplit_eq_zero_of_valuation_lt_one
-- name    : GlobalTheory.WeberSplit.eq_zero_of_valuation_lt_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:59:52.311767+00:00
-- url     : https://prove2.me/theorems/a4cbb51a-337a-59d3-ad17-f15c8b974f19
-- title:
--   Weber Split: eq zero of valuation lt one
-- statement:
--   The Weber Split construction uses the eq zero of valuation lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/PrimesOneModNSplitCompletelyWeberField.lean#L274-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/PrimesOneModNSplitCompletelyWeberField.lean#L274-L288

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_1e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeberInvariantCongruencesImaginaryQuadratic
import Definitions.hex_48.hex_55.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeberValuesFiniteAlgebraicPermutedStatement
import Definitions.hex_5d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NcardPrimesEqFinrankOfFrobeniusFixesStatement
import Definitions.hex_ad.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LatticeDeterminedByInvariants
import Definitions.hex_62.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ModularJExpansionAndPolynomialAndIsIntegral
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_e2.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsRingEquivComplexCompEq
import Definitions.hex_78.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PrimesOneModNSplitCompletelyWeberField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.FieldSize
open scoped IntermediateField
open GlobalTheory GlobalTheory.WeberSplit

theorem GlobalTheory.WeberSplit.eq_zero_of_valuation_lt_one {N : Type} [Field N] (ι : N →+* ℂ)
    (W : ValuationSubring ℂ) {p : ℕ} (hp : p.Prime) (hW : W.valuation p < 1) {d : ℤ} (hd : ¬ (p : ℤ) ∣ d) {x : N}
    (hx : IsIntegral ℤ (d • x⁻¹)) (h : W.valuation (ι x) < 1) : x = 0 := by sorry

-- Prove2me | Theorems.hex_5b.hex_18.Thm_P2M_GlobalTheory_WeberSplit_g__ne_zero_2e1b260abc39
-- name    : P2M_GlobalTheory_WeberSplit_g__ne_zero_2e1b260abc39
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:03:28.838082+00:00
-- url     : https://prove2.me/theorems/5b186eb8-d9e6-5724-8e74-6006d822426c
-- title:
--   P2 M Global Theory Weber Split g  ne zero 2e1b260abc39: P2 M Global Theory Weber Split g  ne zero 2e1b260abc39
-- statement:
--   The P2 M Global Theory Weber Split g  ne zero 2e1b260abc39 construction uses the P2 M Global Theory Weber Split g  ne zero 2e1b260abc39 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/PrimesOneModNSplitCompletelyWeberField.lean#L83-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/PrimesOneModNSplitCompletelyWeberField.lean#L83-L101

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
import Theorems.hex_7f.hex_c8.Thm_P2M_GlobalTheory_CompRat_Weber_g__ne_zero_5a5c069a1462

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
variable (K : IntermediateField ℚ ℂ) [NumberField K] (h2 : Module.finrank ℚ K = 2) (L : PeriodPair)
  (hL : ∀ z, z ∈ L.lattice ↔ ∃ a : 𝓞 K, ((a : K) : ℂ) = z)
include h2 hL

theorem P2M_GlobalTheory_WeberSplit_g__ne_zero_2e1b260abc39 (hd : discr K < -4) : L.g₃ ≠ 0 := by sorry

alias «GlobalTheory».«WeberSplit».«g₃_ne_zero» := P2M_GlobalTheory_WeberSplit_g__ne_zero_2e1b260abc39

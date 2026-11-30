-- Prove2me | Theorems.hex_75.hex_a4.Thm_GlobalTheory_EisensteinCongruence_cubic_dvd
-- name    : GlobalTheory.EisensteinCongruence.cubic_dvd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:30:48.546487+00:00
-- url     : https://prove2.me/theorems/75a4d1f3-9c88-5136-8e7c-6c71b1143c81
-- title:
--   Eisenstein Congruence: cubic dvd
-- statement:
--   The Eisenstein Congruence construction uses the cubic dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/WeierstrassPComplexMultiplicationCongruenceModPr.lean#L224-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/WeierstrassPComplexMultiplicationCongruenceModPr.lean#L224-L248

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_6d.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsWeierstrassPMulOde
import Definitions.hex_d0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_QuotientEqLinearPowCharOfDerivativeEqZero
import Definitions.hex_88.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeierstrassPTorsionIntegralAndDistinctMod
import Definitions.hex_61.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ThreeDistinctRoots
import Definitions.hex_ab.hex_21.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeierstrassPComplexMultiplicationCongruenceModPr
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
open GlobalTheory GlobalTheory.EisensteinCongruence

theorem GlobalTheory.EisensteinCongruence.cubic_dvd (W : ValuationSubring ℂ) (h2 : (2 : ℂ)⁻¹ ∈ W) (g₂ g₃ : W) (F : W[X])
    (h : (4 * X ^ 3 - C (g₂ : ℂ) * X - C (g₃ : ℂ) : ℂ[X]) ∣ F.map W.subtype) :
    (4 * X ^ 3 - C g₂ * X - C g₃ : W[X]) ∣ F := by sorry

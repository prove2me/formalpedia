-- Prove2me | Theorems.hex_8d.hex_3e.Thm_GlobalTheory_EisensteinCongruence_residue_ne_zero_of_inv_mem
-- name    : GlobalTheory.EisensteinCongruence.residue_ne_zero_of_inv_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:31:21.883336+00:00
-- url     : https://prove2.me/theorems/8d3e9625-07ed-5a33-977f-f918b8dd0e36
-- title:
--   Eisenstein Congruence: residue ne zero of inv mem
-- statement:
--   The Eisenstein Congruence construction uses the residue ne zero of inv mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/WeierstrassPComplexMultiplicationCongruenceModPr.lean#L214-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/WeierstrassPComplexMultiplicationCongruenceModPr.lean#L214-L218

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

theorem GlobalTheory.EisensteinCongruence.residue_ne_zero_of_inv_mem (W : ValuationSubring ℂ) (x : W) (h0 : (x : ℂ) ≠ 0)
    (h : (x : ℂ)⁻¹ ∈ W) : IsLocalRing.residue W x ≠ 0 := by sorry

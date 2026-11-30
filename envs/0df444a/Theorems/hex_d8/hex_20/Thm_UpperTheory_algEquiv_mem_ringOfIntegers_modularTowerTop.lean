-- Prove2me | Theorems.hex_d8.hex_20.Thm_UpperTheory_algEquiv_mem_ringOfIntegers_modularTowerTop
-- name    : UpperTheory.algEquiv_mem_ringOfIntegers_modularTowerTop
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:22:23.560267+00:00
-- url     : https://prove2.me/theorems/d820575a-8503-54f8-b8f8-62daf4330c75
-- title:
--   Upper Theory: alg Equiv mem ring Of Integers modular Tower Top
-- statement:
--   The Upper Theory construction uses the alg Equiv mem ring Of Integers modular Tower Top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/EisensteinModularTowers/AlgEquivMemRingOfIntegersModularTowerTop.lean#L26-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/EisensteinModularTowers/AlgEquivMemRingOfIntegersModularTowerTop.lean#L26-L54

import Definitions.hex_fa.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsPrimitiveRootTopZeta
import Definitions.hex_ae.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KmapSubMemOfASet
import Definitions.hex_aa.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_EisensteinModularTowers_AlgEquivMemRingOfIntegersModularTowerTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4 Polynomial
attribute [local instance] algMdl algPoly algRat

theorem UpperTheory.algEquiv_mem_ringOfIntegers_modularTowerTop :
    ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] {ε : Ω →+* ℂ} (X : Tower Ω ε) (M : ℕ) (τ : topL X M ≃ₐ[topF X M] topL X M) (x : topL X M), x ∈ FunctionField.ringOfIntegers Ω (topL X M) → τ x ∈ FunctionField.ringOfIntegers Ω (topL X M) := by sorry

-- Prove2me | Theorems.hex_56.hex_54.Thm_GlobalTheory_PMon_Ram_jumpSum_kernel_le_six_mul
-- name    : GlobalTheory.PMon.Ram.jumpSum_kernel_le_six_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:47:44.522019+00:00
-- url     : https://prove2.me/theorems/56540817-1f15-5e32-bec2-8559854101a6
-- title:
--   Ram: jump Sum kernel le six mul
-- statement:
--   The Ram construction uses the jump Sum kernel le six mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/JumpSumKernelCoboundaryCharLeSixMul.lean#L17-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/JumpSumKernelCoboundaryCharLeSixMul.lean#L17-L54

import Mathlib
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_2a.hex_25.Def_GroundTheory_LocalFields_DifferentGalois
import Definitions.hex_f4.hex_29.Def_GroundTheory_LocalFields_Different
import Definitions.hex_41.hex_30.Def_GroundTheory_LocalFields_Integers
import Definitions.hex_3f.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterModPrimePowKernelGeneratorStatement
import Definitions.hex_9d.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegerCoboundaryAdditiveModPrimePowStatement
import Definitions.hex_bf.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RamificationJumpSumAddTwoMulDifferentExponentLeStatement
import Definitions.hex_9f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SqMulNotMemMaximalIdealPowThreeMulStatement
import Definitions.hex_65.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormalizedValuationOfPrimeOfGaloisExtensionStatement
import Definitions.hex_65.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTraceMemMaximalIdealPowOfDifferentExponentStatement
import Definitions.hex_6d.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegerFixedFieldTraceEqSqMulOfAxStatement
import Definitions.hex_79.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JumpSumKernelCoboundaryCharLeSixMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GlobalTheory.PMon.Ram
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Ram

theorem GlobalTheory.PMon.Ram.jumpSum_kernel_le_six_mul :
    ∀ (F L : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra F L] [ValuativeExtension F L] [FiniteDimensional F L] [IsGalois F L] (p E r : ℕ) (x : L) (a : (L ≃ₐ[F] L) → ℤ), p.Prime → 0 < E → OrdIs L p E → AxIn F L p → (∀ σ : L ≃ₐ[F] L, ∃ z ∈ 𝒪[L], σ x - x = (a σ : L) + (p : L) ^ r * z) → (∃ σ, ¬ (p : ℤ) ^ r ∣ a σ) → ∃ J : Subgroup (L ≃ₐ[F] L), (∀ σ, σ ∈ J ↔ (p : ℤ) ^ r ∣ a σ) ∧ jumpSum (wild F L) ⊤ J ≤ 6 * E := by sorry

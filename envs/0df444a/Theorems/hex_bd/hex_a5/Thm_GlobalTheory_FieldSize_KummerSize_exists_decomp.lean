-- Prove2me | Theorems.hex_bd.hex_a5.Thm_GlobalTheory_FieldSize_KummerSize_exists_decomp
-- name    : GlobalTheory.FieldSize.KummerSize.exists_decomp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T13:56:24.486534+00:00
-- url     : https://prove2.me/theorems/bda581e8-5b17-50a0-af8c-f050b6494aea
-- title:
--   Kummer Size: exists decomp
-- statement:
--   The Kummer Size construction uses the exists decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DegreeRootDiscrBoundKummerFieldOfPowerIdealRoots.lean#L62-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DegreeRootDiscrBoundKummerFieldOfPowerIdealRoots.lean#L62-L116

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_80.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_JointQ
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_9c.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeSupAdd
import Definitions.hex_c7.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeMonotone
import Definitions.hex_c3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SzAdjoinRootOfUnity
import Definitions.hex_1b.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SzFieldRangeEmbedding
import Definitions.hex_ea.hex_66.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeAdjoinKthRoot
import Definitions.hex_84.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsFieldIdealsPrincipal
import Definitions.hex_21.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardFilterLeLogClassNumber
import Definitions.hex_11.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DegreeRootDiscrBoundKummerFieldOfPowerIdealRoots
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Mem GlobalTheory.Mem.Fld GlobalTheory.FieldSize
open scoped IntermediateField nonZeroDivisors
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldSize GlobalTheory.FieldSize.KummerSize
variable {E : Type} [Field E] [NumberField E]
open GlobalTheory.IndefiniteRowSideFullHecke.RootValueClassBasis

theorem GlobalTheory.FieldSize.KummerSize.exists_decomp (b : ClassBasis E) (J : Fin b.k → (Ideal (𝓞 E))⁰)
    (hJc : ∀ i, ClassGroup.mk0 (J i) = ClassGroup.mk E (b.c i)) (γ : Fin b.k → 𝓞 E) (hγ0 : ∀ i, γ i ≠ 0)
    (hγ : ∀ i, (J i : Ideal (𝓞 E)) ^ b.h i = Ideal.span {γ i}) {h : ℕ} (hh : 0 < h) {y : E}
    (hy : y ∈ powIdealElts E h) :
    ∃ (u : (𝓞 E)ˣ) (t : Eˣ) (a m : Fin b.k → ℤ), (∀ i, (h : ℤ) * a i = b.h i * m i) ∧
      y = (u : E) * (t : E) ^ h * ∏ i, (γ i : E) ^ m i := by sorry

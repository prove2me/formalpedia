-- Prove2me | Theorems.hex_cc.hex_e4.Thm_GlobalTheory_HSShort_ColNorm_cnrm_words_le
-- name    : GlobalTheory.HSShort.ColNorm.cnrm_words_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T19:00:20.836214+00:00
-- url     : https://prove2.me/theorems/cce484e0-038a-5b4b-a66c-0f1555507207
-- title:
--   Col Norm: cnrm words le
-- statement:
--   The Col Norm construction uses the cnrm words le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermFamComplexTensorNormColumnUnitSpheresLe.lean#L35-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermFamComplexTensorNormColumnUnitSpheresLe.lean#L35-L88

import Mathlib
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_30.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductOfVectorMultiplicationsMemFiltrationLattiStatement
import Definitions.hex_2a.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermFamComplexTensorNormColumnUnitSpheresLe
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_70.hex_f0.Thm_GlobalTheory_Chow_IsBlockHomogeneous_mul
import Theorems.hex_d7.hex_3f.Thm_GlobalTheory_ProjVar_Var_HasVal_mul
import Theorems.hex_36.hex_c5.Thm_GlobalTheory_ProjVar_Var_SecReg_mul
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HermTools GlobalTheory.HilbertSamuel GlobalTheory.HSChoice GlobalTheory.HSShort
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HSShort GlobalTheory.HSShort.ColNorm
variable {F A : Type} [Field F] [NumberField F] [AddCommGroup A] [Module F A] [Module (𝓞 F) A]
  [IsScalarTower (𝓞 F) F A]

theorem GlobalTheory.HSShort.ColNorm.cnrm_words_le (S : Sys F A) (hS : S.Hyp) (σ : F →+* ℂ) (u : Fin (S.D + 1) × Fin S.N → ℂ)
    (hu : ∀ i, frameNorm (S.fr σ) (fun j => u (i, j)) = 1) :
    ∀ (t : ℕ) (β : Fin t → Fin (S.D + 1)) (j l : ℕ), j + t = l → l ≤ S.T →
      ∀ (m : ℕ) (c : Fin m → ℂ) (f : Fin m → S.V j) (g : (Fin t → Fin S.N) × Fin m → S.V l),
      (∀ e i, (g (e, i) : A) = word S.mul (fun q => Pi.single (e q) 1) (f i)) →
      cnrm (S.nm l) σ (fun p => (∏ q, u (β q, p.1 q)) * c p.2) g ≤ Real.sqrt S.beta ^ t * cnrm (S.nm j) σ c f := by sorry

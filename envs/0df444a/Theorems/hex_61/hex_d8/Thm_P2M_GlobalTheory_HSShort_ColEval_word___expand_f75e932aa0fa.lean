-- Prove2me | Theorems.hex_61.hex_d8.Thm_P2M_GlobalTheory_HSShort_ColEval_word___expand_f75e932aa0fa
-- name    : P2M_GlobalTheory_HSShort_ColEval_word___expand_f75e932aa0fa
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T18:56:07.961487+00:00
-- url     : https://prove2.me/theorems/61d842bb-c4ac-51b2-a420-9260bc8fac38
-- title:
--   P2 M Global Theory HSShort Col Eval word   expand f75e932aa0fa: P2 M Global Theory HSShort Col Eval word   expand f75e932aa0fa
-- statement:
--   The P2 M Global Theory HSShort Col Eval word   expand f75e932aa0fa construction uses the P2 M Global Theory HSShort Col Eval word   expand f75e932aa0fa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianMultiplicationFlatColumnsEval.lean#L44-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianMultiplicationFlatColumnsEval.lean#L44-L56

import Mathlib
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_b6.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductOfVectorMultiplicationsMemFiltrationLatti
import Definitions.hex_00.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianMultiplicationFlatColumnsEval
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
set_option autoImplicit false
noncomputable section
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HermTools GlobalTheory.HilbertSamuel GlobalTheory.HSChoice GlobalTheory.HSShort
open GlobalTheory GlobalTheory.HSShort GlobalTheory.HSShort.ColEval
variable {F A : Type} [Field F] [NumberField F] [AddCommGroup A] [Module F A] [Module (𝓞 F) A]
  [IsScalarTower (𝓞 F) F A] {S : Sys F A} {E A' : Type} [Field E] [Algebra F E] [AddCommGroup A'] [Module E A']
  {s : Fin S.D → Fin S.N → E} {δ : ℕ}

theorem P2M_GlobalTheory_HSShort_ColEval_word___expand_f75e932aa0fa (Φ : S.Flat E A' s δ) : ∀ (t : ℕ) (U : Fin t → Fin S.N → E) (z : A),
    word Φ.mul U (Φ.ι z) =
      ∑ e : Fin t → Fin S.N, (∏ q, U q (e q)) • Φ.ι (word S.mul (fun q => Pi.single (e q) (1 : F)) z)
  := by sorry

alias «GlobalTheory».«HSShort».«ColEval».«word_ι_expand» := P2M_GlobalTheory_HSShort_ColEval_word___expand_f75e932aa0fa

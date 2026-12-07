-- Prove2me | Theorems.hex_6e.hex_ce.Thm_GlobalTheory_HSShort_DetIdeal_finPart_sub_mean_le_deg
-- name    : GlobalTheory.HSShort.DetIdeal.finPart_sub_mean_le_deg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T19:02:19.804809+00:00
-- url     : https://prove2.me/theorems/6ece3e07-4e59-5062-8990-5be864989a59
-- title:
--   Det Ideal: fin Part sub mean le deg
-- statement:
--   The Det Ideal construction uses the fin Part sub mean le deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteHeightSubMeanLeDegreeFullLatticeDetIdeal.lean#L73-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteHeightSubMeanLeDegreeFullLatticeDetIdeal.lean#L73-L146

import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_bf.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulDetSpanSupLeDetSpanLatticeStatement
import Definitions.hex_55.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaxIdealSmulMemOfLtOfRelIndexNeZeroStatement
import Definitions.hex_a5.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexSupSpanSingletonEqAbsNormStatement
import Definitions.hex_18.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexIdealSmulFractionalIdealEqAbsNormNumberFStatement
import Definitions.hex_c3.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BasisDetIntegralSpanEqOneStatement
import Definitions.hex_cd.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSpanCommonDenominatorStatement
import Definitions.hex_c3.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermFamGramDetEqNormSqBasisDetMulStatement
import Definitions.hex_76.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumLogFinitePlaceEqNegLogAbsNormStatement
import Definitions.hex_17.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumLogGaussAbsLeFractionalIdealIndexStatement
import Definitions.hex_fc.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteHeightSubMeanLeDegreeFullLatticeDetIdeal
import Theorems.hex_34.hex_17.Thm_GlobalTheory_HilbertSamuel_Data_ShortFamily_mean
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram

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
open GlobalTheory GlobalTheory.HSShort GlobalTheory.HSShort.DetIdeal

theorem GlobalTheory.HSShort.DetIdeal.finPart_sub_mean_le_deg : ∀ (F V : Type) [Field F] [NumberField F] [AddCommGroup V] [Module F V] [Module (𝓞 F) V] [IsScalarTower (𝓞 F) F V] (nm : HermFam F V) (M : Submodule (𝓞 F) V) (d : ℕ) (b : Module.Basis (Fin d) F V), IsFull M → ∀ (τ : Type) (g : MvPolynomial τ F), g ≠ 0 → (∀ m, coeff m g ∈ Submodule.span (𝓞 F) {y | ∃ v : Fin d → V, (∀ i, v i ∈ M) ∧ y = b.det v}) → finPart g - mean F (fun σ => Real.log (nm.gram σ b).det.re) / 2 ≤ deg nm M := by sorry

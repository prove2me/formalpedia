-- Prove2me | Theorems.hex_b5.hex_ee.Thm_GlobalTheory_CompanionTheory_CFin_norm_matrix_triple_product_le
-- name    : GlobalTheory.CompanionTheory.CFin.norm_matrix_triple_product_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:37:34.567647+00:00
-- url     : https://prove2.me/theorems/b5eeaa0a-fa88-53d6-bf02-6b2712b74197
-- title:
--   CFin: norm matrix triple product le
-- statement:
--   The CFin construction uses the norm matrix triple product le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SiegelImpliesRegularClassFinite.lean#L167-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SiegelImpliesRegularClassFinite.lean#L167-L170

import Mathlib
import Definitions.hex_d8.hex_d9.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_RegularClassTraces_RegClassFin
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_b6.hex_0a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ParabolicLeviDecomposition
import Definitions.hex_67.hex_6d.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_IwahoriSubgroup
import Definitions.hex_3e.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabUpTo
import Definitions.hex_3b.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelCompactTranslateBoundStatement
import Definitions.hex_90.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RegularSemisimpleFlagStabilizerStatement
import Definitions.hex_91.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsWittComplementFrameStatement
import Definitions.hex_03.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameStabilizerFlagCriterionStatement
import Definitions.hex_6b.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameStabilizerFlagConverseStatement
import Definitions.hex_df.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DeepConeWeightRatioBoundStatement
import Definitions.hex_24.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactArchimedeanEntriesBoundedStatement
import Definitions.hex_a6.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusArchimedeanFrameConjugationStatement
import Definitions.hex_93.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinimalParabolicArchimedeanStabilizesStatement
import Definitions.hex_78.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanMatrixPreservesFormStatement
import Definitions.hex_c8.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanRationalEmbeddingMapStatement
import Definitions.hex_44.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactFiniteRationalDenominatorStatement
import Definitions.hex_45.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundedIntegralMatricesFiniteStatement
import Definitions.hex_f9.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RationalPointsEqEmbeddingStatement
import Definitions.hex_69.hex_73.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSideFurther
import Definitions.hex_f0.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelImpliesRegularClassFinite
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CFin
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {n r m : ℕ} {J : Matrix (Fin n) (Fin n) E} {X Y : Matrix (Fin n) (Fin r) E}
  {Z : Matrix (Fin n) (Fin m) E} {Qi : Matrix (Idx r m) (Fin n) E}
omit [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.CFin.norm_matrix_triple_product_le {a b c d : Type} [Fintype b] [Fintype c] (A : Matrix a b ℂ) (M : Matrix b c ℂ)
    (B : Matrix c d ℂ) {α μ β : ℝ} (hA : ∀ i j, ‖A i j‖ ≤ α) (hM : ∀ i j, ‖M i j‖ ≤ μ) (hB : ∀ i j, ‖B i j‖ ≤ β)
    (i : a) (j : d) : ‖(A * M * B) i j‖ ≤ Fintype.card b * Fintype.card c * (α * μ * β) := by sorry

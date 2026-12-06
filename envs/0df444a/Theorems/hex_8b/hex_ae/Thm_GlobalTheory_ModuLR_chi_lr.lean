-- Prove2me | Theorems.hex_8b.hex_ae.Thm_GlobalTheory_ModuLR_chi_lr
-- name    : GlobalTheory.ModuLR.chi_lr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T19:54:51.334971+00:00
-- url     : https://prove2.me/theorems/8baed2f8-6fc2-5c85-ac8b-3a8befaa4eeb
-- title:
--   Modu LR: chi lr
-- statement:
--   The Modu LR construction uses the chi lr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AddHaarLeftRightMulAdelicMatricesModule.lean#L126-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AddHaarLeftRightMulAdelicMatricesModule.lean#L126-L135

import Mathlib
import Definitions.hex_02.hex_89.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CompatibleThetaRestrictions
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_23.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulVecCEApply
import Definitions.hex_72.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HaarModulusProductFormulaTotallyReal
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_3a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddEquivAddHaarCharEqOfIsOpenEmbeddingRestrictStatement
import Definitions.hex_32.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddEquivAddHaarCharProdCongrStatement
import Definitions.hex_f3.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddEquivAddHaarCharMulVecArtinianReducedStatement
import Definitions.hex_2b.hex_89.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HaarModulusOfUnitCompletionsAtPlacesEqProdNormStatement
import Definitions.hex_e4.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsOpenEmbeddingFiniteAdeleOfSPartAndIntegralPartStatement
import Definitions.hex_f0.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteIntegersTopologyStatement
import Definitions.hex_89.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFinsetMatrixPairIntegralOutsideStatement
import Definitions.hex_43.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsOpenEmbeddingPairOfTuplesToTupleOfPairsStatement
import Definitions.hex_27.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdicCompletionIntegersNormEqOneOfMulEqOneStatement
import Definitions.hex_ce.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRestrictScalarsMatrixLeftRightMulAdeleTensStatement
import Definitions.hex_65.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TensorIdeleNormalizedAbsEqAdelicAbsNormStatement
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddHaarLeftRightMulAdelicMatricesModule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ModuLR
open MeasureTheory Topology Matrix NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped NNReal ENNReal TensorProduct

theorem GlobalTheory.ModuLR.chi_lr (F E : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field E] [NumberField E] [Algebra F E] (m n : ℕ)
    [LocallyCompactSpace (Matrix (Fin m) (Fin n) (AF F ⊗[F] E))] [SecondCountableTopology (Matrix (Fin m) (Fin n) (AF F ⊗[F] E))]
    [MeasurableSpace (Matrix (Fin m) (Fin n) (AF F ⊗[F] E))] [BorelSpace (Matrix (Fin m) (Fin n) (AF F ⊗[F] E))]
    (g : GL (Fin m) (AF F ⊗[F] E)) (a : GL (Fin n) (AF F ⊗[F] E)) :
    addEquivAddHaarChar (lrCE g a) = GlobalTheory.Doubling.absE F E (Matrix.GeneralLinearGroup.det g) ^ n *
      GlobalTheory.Doubling.absE F E (Matrix.GeneralLinearGroup.det a) ^ m := by sorry

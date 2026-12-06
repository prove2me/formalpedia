-- Prove2me | Theorems.hex_82.hex_b3.Thm_GlobalTheory_ModuLR_chi_Af__82b392
-- name    : GlobalTheory.ModuLR.chi_Af
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T19:59:00.342265+00:00
-- url     : https://prove2.me/theorems/82b39288-384d-52aa-86f3-5f9ed4aefad5
-- title:
--   Modu LR: chi Af
-- statement:
--   The Modu LR construction uses the chi Af property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AddHaarLeftRightMulAdelicMatricesModule.lean#L26-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AddHaarLeftRightMulAdelicMatricesModule.lean#L26-L95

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

theorem GlobalTheory.ModuLR.chi_Af (F : Type) [Field F] [NumberField F] {κ : Type} [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ (Af F)) (hM : IsUnit M.det) :
    (addEquivAddHaarChar (mulVecCE M hM) : ℝ) = ∏ᶠ v, ‖evalV F v M.det‖ := by sorry

-- Prove2me | Theorems.hex_59.hex_4c.Thm_GlobalTheory_AdelicHaarPure_measurableSet_box
-- name    : GlobalTheory.AdelicHaarPure.measurableSet_box
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:56:42.819297+00:00
-- url     : https://prove2.me/theorems/594c1fbe-a78c-582c-b82f-2c07e6445c9c
-- title:
--   Adelic Haar Pure: measurable Set box
-- statement:
--   The Adelic Haar Pure construction uses the measurable Set box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralAdelicPureTensorEqProductLocal.lean#L18-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralAdelicPureTensorEqProductLocal.lean#L18-L26

import Mathlib
import Definitions.hex_5d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActFromBlocks
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_ef.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarAdelicVectorsBoundsPureTensorsSlices
import Definitions.hex_0f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableEmbeddingAdelicTupleLocalComponents
import Definitions.hex_d5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictedProductIntegralPureTensorEqProd
import Definitions.hex_ae.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralFiniteAdelicFactorOffPlaceStatement
import Definitions.hex_9c.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralAdelicHaarSplitArchimedeanFiniteStatement
import Definitions.hex_46.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicHaarIntegralPointsOneStatement
import Definitions.hex_19.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralAdelicPureTensorEqProductLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix GlobalTheory.VacAny ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RatWeilOp
noncomputable section
open GlobalTheory GlobalTheory.AdelicHaarPure

theorem GlobalTheory.AdelicHaarPure.measurableSet_box (F : Type) [Field F] [NumberField F] (κ : Type) [MeasurableSpace (κ → Af F)] [BorelSpace (κ → Af F)]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    MeasurableSet {y : κ → Af F | ∀ v ∉ S, ∀ i, evalV F v (y i) ∈ v.adicCompletionIntegers F} := by sorry

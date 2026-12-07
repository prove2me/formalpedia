-- Prove2me | Theorems.hex_ca.hex_c4.Thm_GlobalTheory_FinAdeleHaarNorm_isOpen_integral
-- name    : GlobalTheory.FinAdeleHaarNorm.isOpen_integral
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:36:11.571964+00:00
-- url     : https://prove2.me/theorems/cac48d03-594e-56db-a7b9-1417b37a80b3
-- title:
--   Fin Adele Haar Norm: is Open integral
-- statement:
--   The Fin Adele Haar Norm construction uses the is Open integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteAdelicHaarIntegralPointsOne.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteAdelicHaarIntegralPointsOne.lean#L27-L31

import Mathlib
import Definitions.hex_5d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActFromBlocks
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_ef.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarAdelicVectorsBoundsPureTensorsSlices
import Definitions.hex_0f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableEmbeddingAdelicTupleLocalComponents
import Definitions.hex_d5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictedProductIntegralPureTensorEqProd
import Definitions.hex_bc.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicHaarIntegralPointsOne
import Theorems.hex_70.hex_83.Thm_GlobalTheory_AdLat_OpenLat_isOpen_integral
import Theorems.hex_3b.hex_14.Thm_GlobalTheory_IntegralNeighbourhoodZero_isOpen_integral
import Theorems.hex_42.hex_48.Thm_GlobalTheory_IntegralOpen_isOpen_integral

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
open GlobalTheory GlobalTheory.FinAdeleHaarNorm
open scoped RestrictedProduct Topology

theorem GlobalTheory.FinAdeleHaarNorm.isOpen_integral (F : Type) [Field F] [NumberField F] :
    IsOpen {b : Af F | ∀ v : HeightOneSpectrum (𝓞 F), evalV F v b ∈ v.adicCompletionIntegers F} := by sorry

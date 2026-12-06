-- Prove2me | Theorems.hex_4d.hex_1a.Thm_GlobalTheory_FactorExtension_smul_seminorm_cont
-- name    : GlobalTheory.FactorExtension.smul_seminorm_cont
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:26:27.973109+00:00
-- url     : https://prove2.me/theorems/4d1a64fc-9e59-5365-a4b3-9a12532f72fa
-- title:
--   Factor Extension: smul seminorm cont
-- statement:
--   The Factor Extension construction uses the smul seminorm cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MultilinearGKMapExtendsToSmoothVectors.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MultilinearGKMapExtendsToSmoothVectors.lean#L27-L29

import Mathlib
import Definitions.hex_d1.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_KTypeExtension
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_89.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemKFinOfMemLowT
import Definitions.hex_cc.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSmoothCuspFormFrechetModerateGrowthRepStatement
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_71.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SobolevFormEqZeroOnSmoothOfKFiniteDiscreteSeriesStatement
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_13.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfInnerSmooth
import Definitions.hex_c5.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsKFinDRep
import Definitions.hex_bf.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SobBdSeminorm
import Definitions.hex_9f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsMultilinearSlotwiseExtensionOfEquivariantStatement
import Definitions.hex_52.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BilinearBoundOfDenseSecondSlotStatement
import Definitions.hex_69.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemClosureOfForallDualVanishStatement
import Definitions.hex_35.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemSmoothVectorsDiscreteSeriesModelIffStatement
import Definitions.hex_23.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SobolevContinuousModelRepOfSobolevBoundStatement
import Definitions.hex_c7.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultilinearGKMapExtendsToSmoothVectors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FactorExtension
open GlobalTheory.SmoothGlob
variable {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E] [T2Space E]

theorem GlobalTheory.FactorExtension.smul_seminorm_cont {q : Seminorm ℂ E} (hq : Continuous q) (c : NNReal) : Continuous (c • q) := by sorry

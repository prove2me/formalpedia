-- Prove2me | Theorems.hex_c7.hex_8f.Thm_GlobalTheory_CompanionTheory_HCCusp_io_injective
-- name    : GlobalTheory.CompanionTheory.HCCusp.io_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:13:25.826589+00:00
-- url     : https://prove2.me/theorems/c78f5bda-32f4-5290-916c-00e2dcb36c0b
-- title:
--   HCCusp: io injective
-- statement:
--   The HCCusp construction uses the io injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IoInjective.lean#L50-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IoInjective.lean#L50-L51

import Mathlib
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_65.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RderMemAutFormsCuspForms
import Definitions.hex_fe.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CuspidalModerateGrowthRapidDecay
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_2a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DifferentiableOneP
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Definitions.hex_e6.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegrationByPartsRightDerivativeAdelicQuotient
import Definitions.hex_20.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSigmaList
import Definitions.hex_0b.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdelicOpenNeighbourhoodProduct
import Definitions.hex_28.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfEmbedding
import Definitions.hex_f3.hex_19.Def_Development_WeilBound_CoreStatements_MeasureExistence_ExistsMeas
import Definitions.hex_4d.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IoInjective
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_33.hex_da.Thm_GlobalTheory_Doubling_io_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory Matrix
open scoped TensorProduct Topology InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HCCusp
open GlobalTheory.Cusp GlobalTheory.Mem.AutSpace
variable {D : D7} {θ : GlobalTheory.Mem.Th.InfF D} {V : HSp D}

theorem GlobalTheory.CompanionTheory.HCCusp.io_injective (μ : Measure (GA D V)) [μ.IsHaarMeasure] (hθ : IsInfFam θ) :
    Function.Injective (io (V := V) μ hθ) := by sorry

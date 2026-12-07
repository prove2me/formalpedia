-- Prove2me | Theorems.hex_c8.hex_7e.Thm_GlobalTheory_CompanionTheory_HCCusp_der_coe
-- name    : GlobalTheory.CompanionTheory.HCCusp.der_coe
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:13:26.106862+00:00
-- url     : https://prove2.me/theorems/c87eb590-d53d-5380-9e21-34a99b87d09a
-- title:
--   HCCusp: der coe
-- statement:
--   The HCCusp construction uses the der coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IoInjective.lean#L44-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IoInjective.lean#L44-L45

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
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank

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

theorem GlobalTheory.CompanionTheory.HCCusp.der_coe (hθ : IsInfFam θ) (τ : D.what₂.Tau) {X : Matrix (Fin V.rank) (Fin V.rank) ℂ}
    (hX : X ∈ lieAt V τ) (φ : Mc θ V) : (der hθ τ hX φ : GA D V → ℂ) = Rder θ V τ X φ.1 := by sorry

attribute [defeq] GlobalTheory.CompanionTheory.HCCusp.der_coe

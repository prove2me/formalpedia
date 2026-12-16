-- Prove2me | Theorems.hex_6e.hex_5d.Thm_GlobalTheory_AdSpan_span_translates
-- name    : GlobalTheory.AdSpan.span_translates
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:36:41.959804+00:00
-- url     : https://prove2.me/theorems/6e5dbc3a-f59e-5cc0-aafc-088549194868
-- title:
--   Ad Span: span translates
-- statement:
--   The Ad Span construction uses the span translates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaSpanAndGoodRange.lean#L331-L342
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaSpanAndGoodRange.lean#L331-L342

import Mathlib
import Definitions.hex_b0.hex_04.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaTranslateRangeGap
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_3c.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PureTensorOSmul
import Definitions.hex_6b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilFiniteVectorFixedPrincipalLevelCoeffSpaceStatement
import Definitions.hex_39.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLeviFlagOfMemParabolic
import Definitions.hex_15.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCoordLatticeOfSelfDualFrame
import Definitions.hex_09.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCtxBase
import Definitions.hex_50.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeakWeilRepCarriesDerivativesVacuaFockVectors
import Definitions.hex_f5.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelOrthonormalFrameInDomainPeriodLinear
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalUnitaryGroupStructure
import Definitions.hex_eb.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FockPolynomialVectorLaws
import Definitions.hex_2f.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaFormIntegrality
import Definitions.hex_76.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemSpanThetaSeriesOfBoundedHolomorphicStatement
import Definitions.hex_7f.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsContinuousRealScalarCharacterWeakWeilStatement
import Definitions.hex_6c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealPointsUnitaryCharacterEqDetPowerStatement
import Definitions.hex_8f.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactTorusActsFockVectorRowHighestStatement
import Definitions.hex_ef.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HolomorphicUpToFactorOfLoweringKilledTorusWeightStatement
import Definitions.hex_e9.hex_52.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StableFockSpanContainsRowHighestPolynomialsStatement
import Definitions.hex_96.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftFiniteVectorEqTranslateLevelDatumStatement
import Definitions.hex_c9.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFrameChangeWeakWeilRepresentationStatement
import Definitions.hex_1a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockPolynomialVectorsReframeSourceStatement
import Definitions.hex_32.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ReframeVacuumAndLiftVectorStatement
import Definitions.hex_fb.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSeriesEqThetaLiftDefiniteGroupFormStatement
import Definitions.hex_cd.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExtremalVectorValuesLoweringAndTorusStatement
import Definitions.hex_23.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelCharacterPlacesOddAndPrincipalLevelStatement
import Definitions.hex_22.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RevPosRevPos
import Definitions.hex_59.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSpanAndGoodRange
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AdSpan
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : Formalism.L2.DIV.FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)

theorem GlobalTheory.AdSpan.span_translates {X H Y Γ : Type} [Group Γ] [AddCommGroup X] [Module ℂ X] [AddCommGroup H] [Module ℂ H] [AddCommGroup Y]
    [Module ℂ Y] (th : X →ₗ[ℂ] Y) (e : H →ₗ[ℂ] Y) (W : Submodule ℂ Y) (hr : LinearMap.range e = W) (hth : LinearMap.range th = W)
    (ρ : Representation ℂ Γ H) (tr : Γ → Y →ₗ[ℂ] Y) (htr : ∀ g y, e (ρ g y) = tr g (e y)) :
    Submodule.span ℂ {y | ∃ (g : Γ) (x : X), y = tr g (th x)} = W := by sorry

-- Prove2me | Theorems.hex_c9.hex_b1.Thm_GlobalTheory_VecProd_core
-- name    : GlobalTheory.VecProd.core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:47:08.934326+00:00
-- url     : https://prove2.me/theorems/c9b1998f-f1f0-5be8-bbb3-f5c18acb7006
-- title:
--   Vec Prod: core
-- statement:
--   The Vec Prod construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaAtSeesawProductDatumEqVacuumCombinations.lean#L283-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaAtSeesawProductDatumEqVacuumCombinations.lean#L283-L304

import Mathlib
import Definitions.hex_f0.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ProdDat
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_5c.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsPlaceModelTensorIntegralIndicator
import Definitions.hex_d1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceIntegralMatrixIndicatorMemSchwartzBruh
import Definitions.hex_f3.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombinationDisjointPlacesCommuteVacua
import Definitions.hex_5e.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralIndicatorGivesLocalVacuumSplitPlaceStatement
import Definitions.hex_f4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilCharacterSplitPlaceExistsContinuousNontrivia
import Definitions.hex_8a.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceCharacterConductorIntegers
import Definitions.hex_e1.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceIdempotentMulEqZeroOfNePlaceStatement
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsThetaFunOSplitPlacesSchrodingerModelSumStatement
import Definitions.hex_53.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatHalfTensorSplitPlaceSelfDualStatement
import Definitions.hex_cc.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsPlaceModelTensorSplitPlaceLatticeIndicatorStatement
import Definitions.hex_dd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IndicatorLocalHomLatticeMemSchwartzBruhatStatement
import Definitions.hex_af.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HomLatticeAtPlacesCongrLocalLatticesStatement
import Definitions.hex_d8.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MatrixSupportedSplitPlaceOfIsHalfConjSumStatement
import Definitions.hex_b8.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSplitPointWeilCharConductorOneOfUnitsStatement
import Definitions.hex_6d.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaAtSeesawProductDatumEqVacuumCombinations
import Theorems.hex_3d.hex_8b.Thm_Formalism_FourierDecayAlt_P_B1_core
import Theorems.hex_f6.hex_f7.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_core
import Theorems.hex_a9.hex_99.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_core
import Theorems.hex_77.hex_c8.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_core
import Theorems.hex_b8.hex_1d.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_core
import Theorems.hex_69.hex_eb.Thm_Formalism_FourierDecayAlt_P_Fr5_core
import Theorems.hex_93.hex_71.Thm_Formalism_FourierDecayAlt_P_G9_core
import Theorems.hex_34.hex_9c.Thm_Formalism_FourierDecayAlt_P_HenselRootsBounded_core
import Theorems.hex_3c.hex_85.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_B_core
import Theorems.hex_b0.hex_33.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_core
import Theorems.hex_75.hex_56.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_Adic_core
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_1b.hex_00.Thm_Formalism_FourierDecayAlt_P_NthRootMeasurability_core
import Theorems.hex_ef.hex_91.Thm_Formalism_FourierDecayAlt_P_ScalarCastIdentities_core
import Theorems.hex_1c.hex_c0.Thm_Formalism_FourierDecayAlt_P_StrictBoxOrder_core
import Theorems.hex_67.hex_27.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_core
import Theorems.hex_75.hex_0b.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Branch_core
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_5a.hex_39.Thm_Formalism_L2_Th1_F_EtaEis_core
import Theorems.hex_e4.hex_f4.Thm_Formalism_L2_Th1_F_ThreeTermRelation_core
import Theorems.hex_4c.hex_dc.Thm_Formalism_MainNotions_BridgeLemma_TfFacts_core
import Theorems.hex_f6.hex_cd.Thm_Formalism_NormUnitaryCountingLemmas_H1OnPoints_core
import Theorems.hex_a0.hex_81.Thm_Formalism_NormUnitaryCountingLemmas_NMul_comb
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_86.hex_53.Thm_GlobalTheory_AbsFubini_core
import Theorems.hex_c2.hex_4f.Thm_GlobalTheory_CoefInteg_core
import Theorems.hex_96.hex_90.Thm_GlobalTheory_Eis_Conv_core
import Theorems.hex_e2.hex_a3.Thm_GlobalTheory_InertChar_core
import Theorems.hex_13.hex_98.Thm_GlobalTheory_InertDoubleCoset_core
import Theorems.hex_69.hex_ac.Thm_GlobalTheory_IsoCompl_core
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_75.hex_84.Thm_GlobalTheory_QuadSymbol_NormIndex_core
import Theorems.hex_67.hex_1c.Thm_GlobalTheory_SectionRingIso_core
import Theorems.hex_d8.hex_91.Thm_GlobalTheory_SelectIdem_LocDvd_comb
import Theorems.hex_cc.hex_36.Thm_GlobalTheory_TwFour_core
import Theorems.hex_e8.hex_3a.Thm_GlobalTheory_UnRep_WeakApprox_core
import Theorems.hex_3f.hex_0c.Thm_PI_TwistedEisensteinNonvanishing_W_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.LocMod GlobalTheory.SplitWeil ValuativeRel
open GlobalTheory GlobalTheory.VecProd
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {M : Lat S} {M' : Lat T}

theorem GlobalTheory.VecProd.core (hψ : IsStdChar D ψ (-1)) (hM : IsSelfDualC S M) (hM' : IsSelfDualC T M') (f₀ : WO S T → ℂ)
    (hf₀ : Vac ψ S T M M' (fun _ => True) f₀) (n : ℕ) :
    ∀ (L : Fin n → LocPl ψ S T M M'), Function.Injective (fun i => (L i).q.v) →
      ∀ T' : (WO S T → ℂ) →ₗ[ℂ] (WO S T → ℂ),
        IsPlaceModel ψ (symplO S T) (heisO ψ S T) (∑ i, (L i).q.e) (latO S T (M : Set _) (M' : Set _) fun _ => True) 1 f₀ T' →
        T' (prodDat L) = (List.finRange n).foldr (fun i g => comb ψ S T (L i).e (comb ψ S T (L i).o g)) f₀ := by sorry

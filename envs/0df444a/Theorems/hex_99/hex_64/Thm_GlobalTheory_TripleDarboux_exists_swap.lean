-- Prove2me | Theorems.hex_99.hex_64.Thm_GlobalTheory_TripleDarboux_exists_swap
-- name    : GlobalTheory.TripleDarboux.exists_swap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:04:49.34437+00:00
-- url     : https://prove2.me/theorems/9964976d-7d7d-58c1-a7d7-7795fb9f6e63
-- title:
--   Triple Darboux: exists swap
-- statement:
--   The Triple Darboux construction uses the exists swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TripleFrameBaseExists.lean#L58-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TripleFrameBaseExists.lean#L58-L110

import Mathlib
import Definitions.hex_a0.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGoodPlace
import Definitions.hex_a9.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsReading
import Definitions.hex_f2.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramHspOf
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_42.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumTransportAdelicSchwartzThetaTransStatement
import Definitions.hex_dc.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnitaryPartnerDiagStatement
import Definitions.hex_a9.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportedWeilDatumKeepsAdmissibleFormsStatement
import Definitions.hex_f2.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportedWeilDatumIsUnitaryAdelicSchwartzStatement
import Definitions.hex_d4.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousTransportedWeilDatumAdelicSchwartzStatement
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledSchroedingerModelSiegelRuleStatement
import Definitions.hex_be.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDoubledSchrodingerModelTransposedSiegelRulStatement
import Definitions.hex_83.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSelfDualLatticeSpaceFormHermitianNondeg
import Definitions.hex_d6.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianNegTraceZeroInvHermitianUnimodular
import Definitions.hex_fb.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinitePlaceVacuumAnyDarbouxCoordinatesStatement
import Definitions.hex_14.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateUnitaryAdelicIsoMapHaarAndFundamentalDo
import Definitions.hex_cb.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalDarbouxCoordinatesTensorHermitian
import Definitions.hex_8d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallySelfDualLatticeIndicatorIsVacuum
import Definitions.hex_e8.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasArchimedeanCharExponentsConjOfHasInfExp
import Definitions.hex_80.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictsToQuadraticSignPowOfRestrictsToQuadrati
import Definitions.hex_39.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjTauEOverRealPlace
import Definitions.hex_53.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdmissibleCMBaseDataOfSquareTupleStanding
import Definitions.hex_44.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitCompletelyAuxiliaryPlaceOutsideFinset
import Definitions.hex_f8.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHermitianLatticeLocalBases
import Definitions.hex_c8.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNegConjMemberHermitianLatticeSpaceData
import Definitions.hex_98.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridSquareSkewSumSpaceIsSkewHermitianSelfDual
import Definitions.hex_0b.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FrameCoordsMemSelfDualLatticeCoordsIff
import Definitions.hex_68.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LieAlgebrasAtPlaceActFockVectorsByFockOperators
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterUnramifiedOffBad
import Definitions.hex_d8.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemClosedSubgroupOfLocalStabilizerPairs
import Definitions.hex_dc.hex_91.Def_Development_AbelianVarietyTheory_Statements_HaarFundamentalDomain_ExistsHaarFundDom
import Definitions.hex_e9.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeCharUnramifiedAtCofinitelyManyPlacesStatement
import Definitions.hex_1b.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeCharUnramifiedPlaceOfUnramifiedOnePrimeStatement
import Definitions.hex_1e.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyAlgHomCompletionOfSplitPlaceStatement
import Definitions.hex_05.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsWeilDatumCompGroupSwappingSymplecticEquivStatement
import Definitions.hex_79.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryEquivConjOfGramTransposeEqNegStatement
import Definitions.hex_d6.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryEquivInvTransposeOfGramInvStatement
import Definitions.hex_4b.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTransposeGramCoordinateHomeomorphSymplectiStatement
import Definitions.hex_d3.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymplecticHomTransposeGramDarbouxStatement
import Definitions.hex_7c.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TripleFrameBaseExists
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_gram
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_56.hex_36.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_gram
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_ee.hex_76.Thm_GlobalTheory_Algebraise_exists_swap
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_69.hex_57.Thm_GlobalTheory_UnitarySwap_exists_swap
import Theorems.hex_39.hex_42.Thm_PI_TermsAtPtFiniteW_LeviW_gram
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.TripleDarboux
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model)
open GlobalTheory.WeilSchrodinger

theorem GlobalTheory.TripleDarboux.exists_swap {D : D7} {ψ : AddChar (AF D.host.F) ℂ} (S T S' T' : HSp D) (e₁ : Fin T'.rank ≃ Fin S.rank)
    (e₂ : Fin S'.rank ≃ Fin T.rank) (hT' : T'.gramᵀ = -(S.gram.submatrix e₁ e₁))
    (hS' : S'.gram⁻¹ = -(T.gramᵀ.submatrix e₂ e₂)) {χS χT : (AE D)ˣ →* Circle}
    {ω : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)} (hω : IsWeilDatumO ψ S T χS χT ω) :
    ∃ ω' : GA D S' × GA D T' →* Module.End ℂ (WO S' T' → ℂ), IsWeilDatumO ψ S' T' χT χS ω' ∧
      ∀ (g : GA D S) (h : GA D T), ∃ (g' : GA D S') (h' : GA D T'),
        Formalism.L2.Theta.mt T' h' = ((Formalism.L2.Theta.mt S g).map (cA D)).submatrix e₁ e₁ ∧
        Formalism.L2.Theta.mt S' g' = ((Formalism.L2.Theta.mt T h⁻¹).submatrix e₂ e₂)ᵀ ∧
        ∀ (f : WO S' T' → ℂ) (x : Matrix (Fin T.rank) (Fin S.rank) (AE D)),
          ω' (g', h') f (((HMul.hMul x ((S.gram⁻¹).map (incA D)) : Matrix (Fin T.rank) (Fin S.rank) (AE D))ᵀ).submatrix e₁ e₂) =
          ω (g, h) (fun y : Matrix (Fin T.rank) (Fin S.rank) (AE D) =>
            f (((HMul.hMul y ((S.gram⁻¹).map (incA D)) : Matrix (Fin T.rank) (Fin S.rank) (AE D))ᵀ).submatrix e₁ e₂)) x := by sorry

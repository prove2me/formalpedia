-- Prove2me | Theorems.hex_c0.hex_b5.Thm_GlobalTheory_TopZeroFirst_fn_invariant
-- name    : GlobalTheory.TopZeroFirst.fn_invariant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:40:20.564777+00:00
-- url     : https://prove2.me/theorems/c0b59a4a-0b1e-5c4d-99a2-0c726295da3b
-- title:
--   Top Zero First: fn invariant
-- statement:
--   The Top Zero First construction uses the fn invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnfoldingExpansionProductFunctionFixedByKplus.lean#L365-L402
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnfoldingExpansionProductFunctionFixedByKplus.lean#L365-L402

import Mathlib
import Definitions.hex_bb.hex_38.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ColAtFirstPt
import Definitions.hex_2c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProductFunctionTotalTensorInvariantLastArrows
import Definitions.hex_2c.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlippedTensorEigenvalueLaws
import Definitions.hex_a1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatHatStabOfHatL
import Definitions.hex_6a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridStandardVacuumScalarEqProdLocalPlaces
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilLatticeVacuumEqProdSplitPlaceFactors
import Definitions.hex_16.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlatTensorMoveArgumentsLastRowVertex
import Definitions.hex_a5.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StepPointMulPeriodUnipotentGLMeasurePreserving
import Definitions.hex_6c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GoodRowsPrincipalLevelAreRows
import Definitions.hex_cc.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemGLintOfEntries
import Definitions.hex_50.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomTriangleLevelFixesVector
import Definitions.hex_8a.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryIdeleCharEqProdLocOfTameAt
import Definitions.hex_8f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DeterminantIdeleAtSplitPlaceMovedGridNode
import Definitions.hex_a6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StabOfMemCongLev
import Definitions.hex_27.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameReductionEqOneOfCongruentModIdeal
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Definitions.hex_32.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevRowSuccInfUA
import Definitions.hex_f0.hex_89.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnfoldingExpansionProductFunctionFixedByKplus
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_36.hex_08.Thm_Formalism_FG_InvIntVAux_Low_sum
import Theorems.hex_69.hex_40.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_sum
import Theorems.hex_89.hex_15.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_sum
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d0.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_sum
import Theorems.hex_86.hex_aa.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Good_sum
import Theorems.hex_3b.hex_68.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_sum
import Theorems.hex_18.hex_4b.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_sum
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top
import Theorems.hex_5d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_sum
import Theorems.hex_ba.hex_74.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sum
import Theorems.hex_b6.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sum
import Theorems.hex_db.hex_b7.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_sum
import Theorems.hex_9b.hex_73.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_sum
import Theorems.hex_e8.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_sum
import Theorems.hex_11.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_sum
import Theorems.hex_ac.hex_cd.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_sum
import Theorems.hex_7b.hex_0a.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_sum
import Theorems.hex_e3.hex_fc.Thm_Formalism_L2_Col_FunAt_sum
import Theorems.hex_50.hex_94.Thm_Formalism_L2_Col_LinOn_sum
import Theorems.hex_1b.hex_44.Thm_Formalism_L2_Ker_IntOff_sum
import Theorems.hex_cc.hex_4b.Thm_Formalism_L2_Th1_F_EndoZ_T_sum
import Theorems.hex_f5.hex_2e.Thm_Formalism_LT_CoeffP_Bd_sum
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum
import Theorems.hex_fe.hex_4f.Thm_Formalism_PairingDivisionLocalBalance_GeV_sum
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_AbLaw_SecBC_Rep_sum
import Theorems.hex_7f.hex_a4.Thm_GlobalTheory_HeckeParts_CentralRel_top
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_d4.hex_0c.Thm_GlobalTheory_LastSteps_Good_sum
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_bd.hex_a3.Thm_GlobalTheory_MultMem_LinOn_sum
import Theorems.hex_0d.hex_2b.Thm_GlobalTheory_ProdThetaConj_ConjPair_sum
import Theorems.hex_6a.hex_3b.Thm_GlobalTheory_ThetaAlgebraic_Gen_sum
import Theorems.hex_96.hex_df.Thm_GlobalTheory_ThetaAlgebraic_Good_sum
import Theorems.hex_48.hex_28.Thm_GlobalTheory_ThetaConj_CjF_sum
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_91.hex_05.Thm_PI_UnitaryGroupMassFormula_PolyCoef_IsPD_sum
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix ValuativeRel GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.ExpansionInvariance GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.TopZeroInv GlobalTheory.TopLevelInv GlobalTheory.StdFrames
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
noncomputable section
open GlobalTheory GlobalTheory.TopZeroFirst
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {W : G.Weil} {U : Set T}

theorem GlobalTheory.TopZeroFirst.fn_invariant (S : GridChoice W U) {t μ₀ : T} (hL : L.Is μ₀) (hde : Nat.Coprime D.host.pde (D.host.QS * D.host.q) ∧ Nat.Coprime D.host.pde' (D.host.QS * D.host.q))
    (hc : ∀ P ∈ L.Q t, ((Ideal.absNorm D.host.ccK : ℕ) : 𝓞 D.host.E) ∉ P.asIdeal) (ht : t ∈ U) {Φ : G.Datum}
    {β : CosFam G t} {τ : PureDat G t →₀ ℂ} (hexp : S.IsExpansion t Φ β τ) (k : FinPt G (.top 0))
    (hk : finG (G.V (.top 0)) k ∈ G.Kplus)
    (x : ∀ j : Fin D.R.m, WO (G.pS (.top t j : Pair T)) (G.pT (.top t j : Pair T)))
    (y : ∀ i : Fin D.R.m, WO (G.pS (.chi i D.R.m : Pair T)) (G.pT (.chi i D.R.m : Pair T))) :
    (∏ w : locPl G t, ((((locGrid G t w).mu 1 (gdet (kapTop0 S t k w)))⁻¹ : ℂˣ) : ℂ)) *
      (τ.sum fun d a => a * (∏ j, (d.1 j).fn (firstPt t ((S.N.u (.top 0))⁻¹ * k * S.N.u (.top 0)) x j)) *
        ∏ i, (d.2 i).fn (y i)) =
      τ.sum fun d a => a * (∏ j, (d.1 j).fn (x j)) * ∏ i, (d.2 i).fn (y i) := by sorry

-- Prove2me | Theorems.hex_c6.hex_9a.Thm_GlobalTheory_StageGeo_exists_vac
-- name    : GlobalTheory.StageGeo.exists_vac
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:31:22.012492+00:00
-- url     : https://prove2.me/theorems/c69a4480-5cf5-51c3-96d3-e6185d12e055
-- title:
--   Stage Geo: exists vac
-- statement:
--   The Stage Geo construction uses the exists vac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/StageGeoConst.lean#L93-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/StageGeoConst.lean#L93-L107

import Mathlib
import Definitions.hex_b7.hex_bd.Def_Development_AutomorphicArithmetic_LocalEmbeddings_StageGeoDefs
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_66.hex_d6.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsThOEqOfIsLatVacThetaFun
import Definitions.hex_17.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalMatchingOfHoweDualityStatement
import Definitions.hex_12.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleMatchExistenceStatement
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_3c.hex_3c.Def_Development_AutomorphicArithmetic_DivisorFrames_ThetaLiftPureTensorOfIsFinF
import Definitions.hex_d4.hex_94.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsLocalZetaDataRealizingStandardPair
import Definitions.hex_db.hex_e4.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsSeesawIntertwinersOfTriple
import Definitions.hex_c5.hex_52.Def_Development_AutomorphicArithmetic_LocalEmbeddings_StageGeoPass
import Definitions.hex_71.hex_ed.Def_Development_AutomorphicArithmetic_DivisorFrames_ThetaLiftTripleLocalSplitPlaces
import Definitions.hex_0f.hex_f3.Def_Development_AutomorphicArithmetic_DivisorFrames_TripleDualCoordSplitPlacesOfIsPairIsLat
import Definitions.hex_77.hex_f3.Def_Development_AutomorphicArithmetic_LocalEmbeddings_StageGeoConst
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_gram
import Theorems.hex_56.hex_36.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_gram
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_74.hex_85.Thm_GlobalTheory_BigDat_exists_vac
import Theorems.hex_47.hex_8b.Thm_GlobalTheory_ChainFr_Model_exists_vac
import Theorems.hex_27.hex_1a.Thm_GlobalTheory_DefLift_AllPlus_gram
import Theorems.hex_81.hex_24.Thm_GlobalTheory_JointHarm_Sph_gram
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_39.hex_ea.Thm_GlobalTheory_QPl_Inhab_exists_vac
import Theorems.hex_5d.hex_5d.Thm_GlobalTheory_SW_TensVac_Good_vac
import Theorems.hex_bb.hex_28.Thm_GlobalTheory_SmallDatumPure_exists_vac
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_39.hex_42.Thm_PI_TermsAtPtFiniteW_LeviW_gram
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints GlobalTheory.Grid GlobalTheory.ChainFr GlobalTheory.SquareComm GlobalTheory.FinMatch
open scoped TensorProduct ComplexConjugate GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Classical
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Geo piW chrW unifAt latAtV At SInf)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.TripleRead (thO ptO)
open GlobalTheory.AdelicU (evFin splitPrime IsSplitBasis)
open GlobalTheory.BotMatch (evW)
open GlobalTheory.StageGeo
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.StageGeo
variable {D : D7} {T : Type} {A A' WW : HSp D} {X : Tri T A A' WW} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}
  {α β : T → ((AE D)ˣ →* Circle)} {νH : T → Formalism.L2.Host.HChar D.host.E} {S : T → Finset (HeightOneSpectrum (𝓞 D.host.E))}
  {FA : Fr A} {FA' : Fr A'} {FW : Fr WW} {Bs : Base D.host.F D.host.E} {Γ : Geo D.sp.cm.sig A.rank A'.rank}

theorem GlobalTheory.StageGeo.exists_vac {ε : Bool} {S₀ : HSp D} {d : ℕ} {e : Fin d ≃ Fin WW.rank} {Vs : Spc D.host.F D.host.E S₀.rank}
    {Ws : Spc D.host.F D.host.E d} {M : Model D.sp.cm.sig Vs Ws} (hP : IsPair ψ ε S₀ WW e Bs Vs Ws M)
    {ΛS : Submodule (𝓞 D.host.E) (Fin S₀.rank → D.host.E)} {ΛX : Submodule (𝓞 D.host.E) (Fin WW.rank → D.host.E)}
    (hL : IsLat e Vs Ws ΛS ΛX) {s s'} {f : WO (sgn ε S₀) WW → ℂ} (hf : IsVacO ψ θ (sgn ε S₀) WW s s' ΛS ΛX f) :
    ∃ g : SInf D.host.F (Fin S₀.rank × Fin d), g ≠ 0 ∧ f = thO M ψ (sgn ε S₀).gram e (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure g M.vac) := by sorry

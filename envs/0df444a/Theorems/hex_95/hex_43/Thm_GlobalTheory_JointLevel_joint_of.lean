-- Prove2me | Theorems.hex_95.hex_43.Thm_GlobalTheory_JointLevel_joint_of
-- name    : GlobalTheory.JointLevel.joint_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T09:57:57.803452+00:00
-- url     : https://prove2.me/theorems/954362ef-6a0b-5ae8-81c8-d5d3398178a4
-- title:
--   Joint Level: joint of
-- statement:
--   The Joint Level construction uses the joint of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/JointEtaOfAdmissibleTwist.lean#L314-L419
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/JointEtaOfAdmissibleTwist.lean#L314-L419

import Mathlib
import Definitions.hex_6b.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsHecke
import Definitions.hex_fb.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraicFormsLevelGroupEqTwistLevel
import Definitions.hex_c0.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypePlaceLevelPlacesDistinctUnderlying
import Definitions.hex_89.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSplitTwistPlaceOverProductCharacterRamifie
import Definitions.hex_60.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceHeckeOperatorScalarOnSpherical
import Definitions.hex_72.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JointEtaOfAdmissibleTwist
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_c6.hex_13.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_X0
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_68.hex_a6.Thm_Formalism_MainNotions_LemmaBAlt_B2_Dat_low
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_15.hex_41.Thm_GlobalTheory_Mem_Col2_IsSubLev_rat
import Theorems.hex_67.hex_b3.Thm_GlobalTheory_NRows_Inputs_ser
import Theorems.hex_cf.hex_ee.Thm_GlobalTheory_SeriesTie_ExportTie_rat
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
open Formalism.AUTREP (GAf)
open Neutral.B1 (Ideles)
open GlobalTheory.HeckeGal (Gab IsGlobalArtin)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open GlobalTheory.LevCmp
open GlobalTheory.TwistChoice (Reading ReadsAt)
open GlobalTheory GlobalTheory.JointLevel
open scoped TensorProduct
open Formalism.IndefR Formalism.BasicNotions.TH GlobalTheory.MtRead GlobalTheory.MtLev
open Formalism.L2.DIV (redFn rTup levFn kP blockTri blk2 blkOf dBlk upperLeftBlock ext1 G0 Pl)
variable {D : D7}
open Formalism.IndefR.Links Formalism.IndefR.RecTie Formalism.L2.DIV
variable {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL Γ Pl0 I0 (List ℕ) T D.R.m} {Ks : Type} [Field Ks]
  [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat3 D A3 Ks} {F : Face3 D A3} {X0 : BaseLevelRowSide D}
  {cG : G0 R.Pg D.R.r ≃* G0g D.nd}

theorem GlobalTheory.JointLevel.joint_of {Y : R3.Read (A3 := A3) R.toRealDat F.lv2 X0} {M : MtFam D} (ad : MtAd Y M) {kKs : Ks →+* ↥D.LL0} {hk}
    {In : RatIn D (ratDatR R cG kKs hk)} (rat : RatAd Y cG kKs hk In) {cf : CharFrame D} {Rw low Pq}
    (Bs : SideB D cf Rw low Pq (ratDatR R cG kKs hk) In.hL In.eig In.θ) {YS : NExpRealS R cG (ratDatR R cG kKs hk)} {v₀}
    (ser : SerAt YS v₀ Bs.exp ad.PV cf Pq) (hlev : R.toLevCh.Is A3.A.μ0) (hK : Keep (A3 := A3) R.toRealDat F.lv2 cG)
    (hPq : ∀ v, NG.OverPl (Pq v) v) (hel : Elem D) (hQ : ∀ t, ∀ PP ∈ R.Q t, PP ∈ Set.range Pq)
    {μ : D.what₂.Tup} (hμ : Used0 D μ) (j : Fin D.R.m) {η : HChar D.host.E} (hη : η = R.C.mu0 j * R.xiH (Y.tupT μ))
    {i : D.ntw.Tw} (b : Bool) {k : ℕ} {Q : Finset (PlE D.host)} {ψ : G D.host.E D.nd.Om →* (D.ntw.Ok i k)ˣ}
    (hA : NX.AdmTw D i k Q ψ) (hT : IntegralHeckeForms.TwOK i k Q ψ) :
    Joint η (M μ (j.1 + 1) (by omega) (by omega)) Bs.exp b hA j := by sorry

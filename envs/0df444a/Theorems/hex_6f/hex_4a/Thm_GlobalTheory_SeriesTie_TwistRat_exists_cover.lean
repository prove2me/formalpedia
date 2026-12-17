-- Prove2me | Theorems.hex_6f.hex_4a.Thm_GlobalTheory_SeriesTie_TwistRat_exists_cover
-- name    : GlobalTheory.SeriesTie.TwistRat.exists_cover
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:54:51.464488+00:00
-- url     : https://prove2.me/theorems/6f4ad424-41da-5516-bb48-8d67ff0ac2f6
-- title:
--   Twist Rat: exists cover
-- statement:
--   The Twist Rat construction uses the exists cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RatTwistOfIsRatScalar.lean#L243-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RatTwistOfIsRatScalar.lean#L243-L301

import Mathlib
import Definitions.hex_3e.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeltaPrimeIsAuxiliarySplitSquarefreeLevel
import Definitions.hex_d4.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAuxiliarySquarefreeLevelTwistPlaces
import Definitions.hex_ba.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChangeOfSplittingPair
import Definitions.hex_49.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistingCharacterAdmissibleGaloisTwistGood
import Definitions.hex_43.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumPowersUnramifiedEtaTilde
import Definitions.hex_b5.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NatCastMemConj
import Definitions.hex_16.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SeriesRatSOf
import Definitions.hex_c9.hex_11.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LevelOfOfSameBut
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_d7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RatTwistOfIsRatScalar
import Theorems.hex_e5.hex_23.Thm_Formalism_FourierDecayAlt_P_GeometricRayBounds_nexp
import Theorems.hex_3e.hex_76.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_MW
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_18.hex_c4.Thm_Formalism_FrobeniusOrbits_Final_splitK
import Theorems.hex_07.hex_9c.Thm_Formalism_HC_Der_splitK
import Theorems.hex_5b.hex_28.Thm_GlobalTheory_AffineCover_exists_cover
import Theorems.hex_d9.hex_d8.Thm_GlobalTheory_Algebraise_exists_cover
import Theorems.hex_fa.hex_45.Thm_GlobalTheory_AmpleSpread_exists_cover
import Theorems.hex_45.hex_ed.Thm_GlobalTheory_ClsVal_ValuesTest_exists_cover
import Theorems.hex_10.hex_a3.Thm_GlobalTheory_CovTop_Inhab_exists_cover
import Theorems.hex_d9.hex_a0.Thm_GlobalTheory_GenericKTriv_exists_cover
import Theorems.hex_6b.hex_da.Thm_GlobalTheory_IsAmpleLB_exists_cover
import Theorems.hex_fc.hex_42.Thm_GlobalTheory_LevelQuotRep_exists_cover
import Theorems.hex_bd.hex_e1.Thm_GlobalTheory_ProductAcyclic_exists_cover
import Theorems.hex_e6.hex_f3.Thm_GlobalTheory_RaisedAmple_exists_cover
import Theorems.hex_1a.hex_06.Thm_GlobalTheory_RepsObj_exists_cover
import Theorems.hex_49.hex_da.Thm_GlobalTheory_SeriesTie_UnivRat_exists_cover
import Theorems.hex_94.hex_61.Thm_GlobalTheory_ThetaInversion_chi
import Theorems.hex_6e.hex_ff.Thm_GlobalTheory_TorsionCover_exists_cover
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_36.hex_ac.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_cover
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_b7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_tw
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.IndefR.Links IsDedekindDomain NumberField GlobalTheory.ExportSeries Formalism.L2.Pj GlobalTheory.CoverRead GlobalTheory.IndefiniteRowSideFullHecke.RationalRayLevels GlobalTheory.ConjTwist
open Formalism.L2.Host (embLL0)
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
noncomputable section
open GlobalTheory GlobalTheory.SeriesTie GlobalTheory.SeriesTie.TwistRat
variable {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 I0 T0 : Type} {A3 : FamIn3 D.what₂.LL Γ Pl0 I0 (List ℕ) T0 D.R.m}
open Classical

theorem GlobalTheory.SeriesTie.TwistRat.exists_cover (hRF : GlobalTheory.NT.RayField) {T : CoreJ D} [Algebra T.Q.c.F D.what₂.LL] {Rl : RealDat3 D A3 T.Q.c.F}
    {cG : G0 Rl.Pg D.R.r ≃* G0g D.nd} {S : NX.RatDat D.ntw} (YS : NX.NExpRealS Rl cG S) {F : Face D A3.A}
    (κ : ∀ j : Fin D.R.m, WeightFamilies.Wt D ((j : ℕ) + 1)) (v₀ : ∀ (j : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (Rl.MW j σ).Vec)
    {ρ : Setup D.ntw} (hρ : ρ.Good) (hpin : RealPin Rl cG ρ) (hU : ρ.LevelOf D.nexp) (i : D.ntw.Tw) (j : Fin D.R.m)
    (b : Bool) (hT : LawsJ T) (hcore : GlobalTheory.Hk3.Core Rl.toRealDat F) (hti : TieIn T Rl.toRealDat κ v₀)
    (hgal : IsGalois ℚ D.LL0) (hval : Formalism.L2.Host.ValLL0 D Rl.C)
    (hray : RayIn D (D.host.g 0 * D.host.g 1 * D.host.pde * D.host.pde') (embLL0 D).fieldRange)
    (hroots : ∀ (k : Fin 2) (z : ℂ), z ^ (D.host.g k * (D.host.g k - 1)) = 1 → z ∈ (embLL0 D).fieldRange)
    (hsplit : D.host.cls D.host.pde = .splitK ∧ D.host.cls D.host.pde' = .splitK)
    (k : ℕ) (Q : Finset (Pl D.host.E)) (ψ : Formalism.ConjugateSelfDual.G D.host.E D.nd.Om →* (D.ntw.Ok i k)ˣ) (htw : TwOK i k Q ψ)
    (hcls : ClsQ (D := D) Q) :
    ∃ C : Cover T ((j : ℕ) + 1) T.σ₀, GoodCover T Rl.toRealDat j C (κ j).n ∧ (embLL0 D).fieldRange ≤ C.σ₂.fieldRange ∧
      C.σ₂.fieldRange ≤ (ρ.ek i b k).fieldRange ∧
      (∀ PP ∈ (ρ.B i j b).de.Q ∪ (ρ.tw i b k Q ψ).Q, ((C.d.pd : ℕ) : 𝓞 D.host.E) ∈ PP.asIdeal) ∧
      (∀ x, (((ρ.B i j b).de.chi x : Circle) : ℂ) ∈ C.σ₂.fieldRange) ∧
      (∀ x, (((ρ.tw i b k Q ψ).chi x : Circle) : ℂ) ∈ C.σ₂.fieldRange) ∧
      (∀ p, (((ρ.B i j b).G.P.chi p : ℂˣ) : ℂ) ∈ C.σ₂.fieldRange) ∧
      (∀ PP ∈ (ρ.B i j b).G.Pg, ∀ u, (((ρ.B i j b).G.mu PP u : Circle) : ℂ) ∈ C.σ₂.fieldRange) ∧
      (∃ n : ℕ, 0 < n ∧ ∀ x, ((ρ.B i j b).de.chi * (ρ.tw i b k Q ψ).chi) x ^ n = 1) ∧
      (∀ PP ∈ (ρ.B i j b).de.Q ∪ (ρ.tw i b k Q ψ).Q,
        ((D.host.QS * D.host.q * Ideal.absNorm D.host.ccK : ℕ) : 𝓞 D.host.E) ∉ PP.asIdeal) := by sorry

-- Prove2me | Theorems.hex_6a.hex_af.Thm_Formalism_MainNotions_ColumnSystems_Pf_TF_lift_one
-- name    : Formalism.MainNotions.ColumnSystems.Pf.TF.lift_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T00:43:13.661481+00:00
-- url     : https://prove2.me/theorems/6aaf6278-7619-581e-a271-a3bdefa17dd6
-- title:
--   TF: lift one
-- statement:
--   The TF construction uses the lift one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/MulMatQOne.lean#L107-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/MulMatQOne.lean#L107-L142

import Definitions.hex_ef.hex_3c.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_LaTwInvT
import Definitions.hex_7f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SettingCZ
import Definitions.hex_22.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_MulMatQOne
import Theorems.hex_02.hex_05.Thm_Formalism_GM_DimensionMonotonicity_pol_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9d.hex_b2.Thm_Formalism_L2_G_Model_Bm_eq
import Theorems.hex_d2.hex_e2.Thm_Formalism_L2_G_Model_Lin_Pol
import Theorems.hex_4a.hex_e3.Thm_Formalism_L2_G_Model_Lin_comp
import Theorems.hex_de.hex_3e.Thm_Formalism_L2_G_Model_Lin_one
import Theorems.hex_b0.hex_50.Thm_Formalism_L2_G_Model_Lin_smul
import Theorems.hex_03.hex_f8.Thm_Formalism_L2_G_Model_Mx_det
import Theorems.hex_14.hex_f2.Thm_Formalism_L2_G_Model_Th0_inj
import Theorems.hex_77.hex_35.Thm_Formalism_L2_G_Model_dual_edgeBasis
import Theorems.hex_20.hex_0b.Thm_Formalism_L2_G_Model_edgeLat_of
import Theorems.hex_05.hex_dd.Thm_Formalism_L2_G_Model_edgePlane
import Theorems.hex_a1.hex_a9.Thm_Formalism_L2_G_Model_gen_A
import Theorems.hex_78.hex_7e.Thm_Formalism_L2_G_Model_gen_R
import Theorems.hex_2a.hex_67.Thm_Formalism_L2_G_Model_gen_equiv
import Theorems.hex_75.hex_40.Thm_Formalism_L2_G_Model_invT_mul_D
import Theorems.hex_ca.hex_36.Thm_Formalism_L2_G_Model_kapR_alg
import Theorems.hex_47.hex_b6.Thm_Formalism_L2_G_Model_la_tw_inv
import Theorems.hex_29.hex_4f.Thm_Formalism_L2_G_Model_la_tw_mul
import Theorems.hex_1a.hex_ab.Thm_Formalism_L2_G_Model_la_tw_transpose
import Theorems.hex_10.hex_08.Thm_Formalism_L2_G_Model_letterWt_anti
import Theorems.hex_7c.hex_f9.Thm_Formalism_L2_G_Model_lift_eq
import Theorems.hex_27.hex_f0.Thm_Formalism_L2_G_Model_map_Pol
import Theorems.hex_55.hex_06.Thm_Formalism_L2_G_Model_mem_Pol
import Theorems.hex_9f.hex_ab.Thm_Formalism_L2_G_Model_mem_scale2
import Theorems.hex_40.hex_25.Thm_Formalism_L2_G_Model_mem_tens_dw
import Theorems.hex_a5.hex_8e.Thm_Formalism_L2_G_Model_mem_tens_nabla
import Theorems.hex_9b.hex_a4.Thm_Formalism_L2_G_Model_pQ_ne
import Theorems.hex_30.hex_ea.Thm_Formalism_L2_G_Model_p_eq
import Theorems.hex_75.hex_a1.Thm_Formalism_L2_G_Model_pol_iff
import Theorems.hex_10.hex_bd.Thm_Formalism_L2_G_Model_tens_Le
import Theorems.hex_9a.hex_6f.Thm_Formalism_L2_G_Model_tensor_lattice_twist_eq
import Theorems.hex_df.hex_d5.Thm_Formalism_L2_G_Model_w_ne
import Theorems.hex_ff.hex_76.Thm_Formalism_MainNotions_ColumnSystems_Pf_letterWt_anti
import Theorems.hex_70.hex_7d.Thm_Formalism_MainNotions_G_LatticeSystems_H0_eq_twisted_nabla
import Theorems.hex_2c.hex_fe.Thm_Formalism_MainNotions_G_LatticeSystems_la_indep
import Theorems.hex_86.hex_5f.Thm_Formalism_MainNotions_G_LatticeSystems_la_tw_det
import Theorems.hex_db.hex_3b.Thm_Formalism_MainNotions_G_LatticeSystems_lb_D_det
import Theorems.hex_cc.hex_18.Thm_Formalism_MainNotions_Pf14_edgePlane

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.TF
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
open Formalism.MainNotions.G.LatticeSystems (la_tw lb_D la_tw_det lb_D_det H0_eq_twisted_nabla la_indep)
open Formalism.L2.G.Model (Lin Th0 Aa Lin_comp Lin_one Lin_Pol Lin_smul Th0_inj mem_tens_nabla mem_tens_dw map_Pol mem_Pol VS
  letterWt_anti tensor_lattice_twist_eq tens_Le edgeLat_of la_tw_mul la_tw_transpose la_tw_inv dE invT_mul_D dual_edgeBasis w_ne p_eq
  pQ_ne kapR kapR_alg lift_eq Bm Bm_eq Mx Mx_det Avec pol_iff thF gen_equiv gen_A gen_R mem_scale2 edgePlane)
open Formalism.L2.G.Model.TS
variable {p n' : ℕ} [Fact p.Prime] {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
  [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {jO : W →+* O} {w : O}

theorem Formalism.MainNotions.ColumnSystems.Pf.TF.lift_one (hS : HidaSetting p n' W Qq O Kf ι σ jO w) (φ : WF p n' ≃+* W) (hφ : IsWittIdent σ φ) (m : ℕ)
    (TT : Finset (Fin n')) (aT bT : Fin n' → ℕ) (h : Matrix (Fin (m + 1)) (Fin (m + 1)) Qq) (hh : IsUnit h.det)
    (F : MvPolynomial ((TT × Bool) × Fin (m + 1)) (KK O)) (hF : F ∈ Pol (KK O) (m + 1) (hhDegs TT aT bT)) :
    letI : Algebra (WF p n') O := algOfIdent jO φ
    map (kapR hS) (liftSubst p n' O w 1 (hhLetters TT) (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) (WF p n')) F) =
      (algebraMap O Kf w ^ Avec (vecH TT) (hhDegs TT aT bT)) •
        Lin (fun x : TT × Bool => Aa x.2 (la_tw ι σ x.1.val.val h * lb_D (m + 1) 1 (algebraMap O Kf w)))
          (Lin (fun x : TT × Bool => Aa x.2 (la_tw ι σ x.1.val.val h)⁻¹) (map (kapR hS) F)) := by sorry

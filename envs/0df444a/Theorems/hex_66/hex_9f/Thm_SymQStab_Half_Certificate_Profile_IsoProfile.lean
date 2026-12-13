-- Prove2me | Theorems.hex_66.hex_9f.Thm_SymQStab_Half_Certificate_Profile_IsoProfile
-- name    : SymQStab.Half.Certificate.Profile_IsoProfile
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T22:58:54.085414+00:00
-- url     : https://prove2.me/theorems/669f1dfd-3195-5aa4-8cc7-c28bc2cff7f5
-- title:
--   Analytic properties of the glued Gaussian profile
-- statement:
--   Analytic properties of the glued Gaussian profile. The conjunction records the soundness properties of this analytic stage that are used in the following steps of the half-order proof.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Profile/IsoProfile.lean

import Definitions.hex_c5.hex_ab.Def_YuHalf_Profile_IsoHelpers
import Definitions.hex_6e.hex_59.Def_YuHalf_Kernel_Defs
import Definitions.hex_09.hex_49.Def_YuHalf_Cert_YTableP3
import Definitions.hex_19.hex_cb.Def_YuHalf_Cert_Ball96Sound
import Definitions.hex_77.hex_43.Def_YuHalf_Cert_JetSound
import Definitions.hex_a6.hex_d3.Def_YuHalf_Cert_Check0Eval
import Definitions.hex_b7.hex_fd.Def_YuHalf_Cert_Check1Eval
import Definitions.hex_12.hex_ae.Def_YuHalf_Cert_Check2Eval
import Definitions.hex_4b.hex_46.Def_YuHalf_Cert_Check3Eval
import Definitions.hex_a2.hex_0a.Def_YuHalf_Cert_Check4Eval
import Definitions.hex_96.hex_f7.Def_QStab_Stage2_Induction
import Definitions.hex_76.hex_c3.Def_QStab_Stage1_Hull
import Definitions.hex_be.hex_ab.Def_YuHalf_Interface_Kernel_Check0
import Definitions.hex_47.hex_f4.Def_YuHalf_Interface_Profile_IsoProfile
import Definitions.hex_46.hex_2d.Def_YuHalf_Interface_Profile_Check1
import Definitions.hex_98.hex_01.Def_YuHalf_Interface_Check2_Reg123_Ball
import Definitions.hex_8a.hex_58.Def_YuHalf_Interface_Check2_Regions123
import Definitions.hex_1d.hex_3d.Def_YuHalf_Interface_Check2_Reg4_Common
import Definitions.hex_3f.hex_e7.Def_YuHalf_Interface_Duality_CSReduction
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
open Classical
open YuHalf.Cert
open YuHalf.Cert.ProfileEval
open YuHalf.Profile.IsoHelpers
open YuHalf.Profile

theorem SymQStab.Half.Certificate.Profile_IsoProfile :
    (∀ {c : ℝ} (hc0 : a1_iso ≤ c) (hc1 : c ≤ 1 / 2), e_iso c ∈ Set.Icc (0 : ℝ) 2 ∧
    erfInt_real (e_iso c) = (Real.sqrt Real.pi / 2) * (1 - 2 * c)) ∧
    (∀ (c : ℝ), 0 < Y_iso c) ∧
    (∀ {c : ℝ} (hc0 : a1_iso ≤ c) (hc1 : c ≤ 1 / 2), Y_iso c = Y_ext c) ∧
    (∀ {c : ℝ} (hc0 : a1_iso ≤ c) (hc1 : c ≤ 1 / 2), Y_iso_deriv c = Y_ext_deriv c) ∧
    (e_iso (1 / 2) = 0) ∧
    (Y_iso_deriv (1 / 2) = 0) ∧
    (∀ {c : ℝ} (hc0 : a1_iso ≤ c) (hc1 : c ≤ 1 / 2), HasDerivWithinAt Y_iso (Y_iso_deriv c) (Set.Icc a1_iso (1 / 2)) c) ∧
    (Bmem cA1 a1_iso) ∧
    (Bmem cA2 a2_iso) ∧
    (Bmem cY1 (Y_iso a1_iso)) ∧
    (Bmem cY1p (Y_iso_deriv a1_iso)) ∧
    (Bmem rhoIso rho_iso_real) ∧
    (Bmem kap0Iso kap0_iso_real) ∧
    (1 < rho_iso_real) ∧
    (0 < kap0_iso_real) ∧
    (∀ (c : ℝ), S_iso (1 - c) = S_iso c) ∧
    (∀ (c : ℝ), S_iso_deriv (1 - c) = -S_iso_deriv c) ∧
    (S_iso 0 = 0) ∧
    (S_iso 1 = 0) ∧
    (S_iso (1 / 2) = 1) ∧
    (∀ {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ a1_iso), S_iso c = kap0_iso_real * c) ∧
    (∀ {c : ℝ} (hc0 : a2_iso ≤ c) (hc1 : c ≤ 3 / 4), S_iso c = Y_ext c) ∧
    (∀ {c : ℝ} (hc0 : a2_iso ≤ c) (hc1 : c ≤ 3 / 4), S_iso_deriv c = Y_ext_deriv c) ∧
    (∀ {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1), HasDerivAt S_iso (S_iso_deriv c) c) ∧
    (ContinuousOn S_iso (Set.Icc 0 1)) ∧
    (Continuous S_iso_deriv) ∧
    (ContinuousOn S_iso_deriv (Set.Icc 0 1)) ∧
    (AntitoneOn S_iso_deriv (Set.Icc 0 1)) ∧
    (ConcaveOn ℝ (Set.Icc 0 1) S_iso) ∧
    (StrictMonoOn S_iso (Set.Icc 0 (1 / 2))) ∧
    (∀ {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1), 0 ≤ S_iso c) ∧
    (∀ {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1), 0 < S_iso c) ∧
    (∀ {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1), S_iso c ≤ 1) ∧
    (AntitoneOn S_iso (Set.Icc (1 / 2) 1)) ∧
    (∀ {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1), S_iso b - S_iso a ≤ kap0_iso_real * (b - a)) ∧
    (∀ {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1), S_iso c ≤ kap0_iso_real * c) ∧
    (cA1.ok = true ∧ cA1.R = 0 ∧ cA1.mid = a1_iso) ∧
    (cA2.ok = true ∧ cA2.R = 0 ∧ cA2.mid = a2_iso) ∧
    (B.half.ok = true ∧ B.half.R = 0 ∧ B.half.mid = 1 / 2) ∧
    (Bmem fastKap0Iso kap0_iso_real) ∧
    (Bmem fastRhoIso rho_iso_real) ∧
    (Bmem fastCY1 (Y_iso a1_iso)) ∧
    (Bmem fastCY1p (Y_iso_deriv a1_iso)) ∧
    (Bmem B.fastPi Real.pi) ∧
    (∀ (b : B) (okPt : Bool) {x : ℝ} (h : okPt = true → Bmem b x), Bmem ⟨b.M, b.R, band okPt b.ok⟩ x) ∧
    (∀ (b : Bool), band true b = b) ∧
    (∀ {cB : B} {c : ℝ} (hc : Bmem cB c) (hc0 : 0 ≤ c) (hc1 : c ≤ 1), Bmem (SValPt cB) (S_iso c)) ∧
    (∀ {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hknot : ¬IsIsoKnot c), HasDerivAt S_iso_deriv (S_iso_deriv2 c) c) ∧
    (∀ (M R : Nat) (k : Bool), (B.mk M R k).M = M) ∧
    (∀ (M R : Nat) (k : Bool), (B.mk M R k).R = R) ∧
    (∀ (M R : Nat) (k : Bool), (B.mk M R k).ok = k) ∧
    (∀ (a : B), a.lower01 = B.mk (Nat.add B.cO (B.natMin B.cS (B.loNat a))) 0 a.ok) ∧
    (∀ (a : B), a.upper01 = B.mk (Nat.add B.cO (B.natMin B.cS (B.hiNat a))) 0 a.ok) ∧
    (∀ (a : B), (a.lower01).ok = a.ok) ∧
    (∀ (a : B), (a.upper01).ok = a.ok) ∧
    (∀ (a : B), (a.lower01).R = 0) ∧
    (∀ (a : B), (a.upper01).R = 0) ∧
    (∀ (a : B), (a.lower01).M = Nat.add B.cO (B.natMin B.cS (B.loNat a))) ∧
    (∀ (a : B), (a.upper01).M = Nat.add B.cO (B.natMin B.cS (B.hiNat a))) ∧
    (∀ {x y : ℕ} (h : y ≤ x), B.natMin x y = y) ∧
    (∀ {a : B} (h0 : 0 ≤ a.lbOf) (h1 : a.lbOf ≤ 1), (a.lower01).mid = a.lbOf) ∧
    (∀ {a : B} (h0 : 0 ≤ a.ubOf) (h1 : a.ubOf ≤ 1), (a.upper01).mid = a.ubOf) ∧
    (∀ {a b : B}
    (ha_ok : a.ok = true) (hb_ok : b.ok = true)
    (ha_R : a.R = 0) (hb_R : b.R = 0) (hlt : a.mid < b.mid), B.lt a b = true) ∧
    (∀ {ul uh : B} {u : ℝ}
    (hul_ok : ul.ok = true) (huh_ok : uh.ok = true)
    (hul_R : ul.R = 0) (huh_R : uh.R = 0)
    (hul0 : 0 ≤ ul.mid) (hul_u : ul.mid ≤ u) (hu_uh : u ≤ uh.mid) (huh1 : uh.mid ≤ 1),
    let wPair :=
      bsel (B.le uh B.half) (ul, uh)
        (bsel (B.le B.half ul) ((B.sub B.one uh).lower01, (B.sub B.one ul).upper01)
          ((B.min ul (B.sub B.one uh).lower01).lower01, B.half))
    let w := if u ≤ 1 / 2 then u else 1 - u
    wPair.1.ok = true ∧ wPair.2.ok = true ∧ wPair.1.R = 0 ∧ wPair.2.R = 0 ∧
    0 ≤ wPair.1.mid ∧ wPair.1.mid ≤ w ∧ w ≤ wPair.2.mid ∧ wPair.2.mid ≤ 1 / 2) ∧
    (∀ (b : Bool), bor true b = true) ∧
    (∀ {a b : B} (h : B.le a b = true), a.ok = true ∧ b.ok = true) ∧
    (∀ {H H' H'' : ℝ → ℝ} {K : Finset ℝ} {cA cB L2 : ℝ}
    (hc : cA ≤ cB)
    (hC1 : ∀ x ∈ Set.Icc cA cB, HasDerivWithinAt H (H' x) (Set.Icc cA cB) x)
    (hH'_cont : ContinuousOn H' (Set.Icc cA cB))
    (hC2 : ∀ x ∈ Set.Ioo cA cB, x ∉ K → HasDerivAt H' (H'' x) x ∧ L2 ≤ H'' x), let cM := (cA + cB) / 2
    ∀ c ∈ Set.Icc cA cB,
      H cM + H' cM * (c - cM) + (L2 / 2) * (c - cM) ^ 2 ≤ H c) := by sorry

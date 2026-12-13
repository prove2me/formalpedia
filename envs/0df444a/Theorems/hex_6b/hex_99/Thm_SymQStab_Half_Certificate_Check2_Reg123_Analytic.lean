-- Prove2me | Theorems.hex_6b.hex_99.Thm_SymQStab_Half_Certificate_Check2_Reg123_Analytic
-- name    : SymQStab.Half.Certificate.Check2_Reg123_Analytic
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T22:54:44.177564+00:00
-- url     : https://prove2.me/theorems/6b99c8e4-6859-5888-97b4-7e1f8ec2d89b
-- title:
--   Analytic monotonicity and concavity for the two-point comparison
-- statement:
--   Analytic monotonicity and concavity for the two-point comparison. The conjunction records the soundness properties of this analytic stage that are used in the following steps of the half-order proof.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Check2/Reg123_Analytic.lean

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
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Kernel
open YuHalf.Check2

theorem SymQStab.Half.Certificate.Check2_Reg123_Analytic :
    (0 < cL_real) ∧
    (0 < 4 * cL_real) ∧
    (∀ {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1), HasDerivAt G_kern (deriv G_kern p) p) ∧
    (∀ {p : ℝ} (hp0 : 0 < p), G_deriv1 p = deriv G_kern p) ∧
    (∀ {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1), G_deriv1 p ≤ 4 * cL_real) ∧
    (ContinuousOn fSh_real (Set.Icc 0 1)) ∧
    (∀ {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1), HasDerivAt fSh_real (1 - deriv G_kern p / (4 * cL_real)) p) ∧
    (∀ {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hder : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x), ∃ c ∈ Set.Ioo a b, f b - f a = f' c * (b - a)) ∧
    (∀ {f f' : ℝ → ℝ} {lo hi a b M : ℝ}
    (_hM : 0 ≤ M) (ha : lo ≤ a ∧ a ≤ hi) (hb : lo ≤ b ∧ b ≤ hi)
    (hcont : ContinuousOn f (Set.Icc lo hi))
    (hder : ∀ x ∈ Set.Ioo lo hi, HasDerivAt f (f' x) x ∧ |f' x| ≤ M), |f b - f a| ≤ M * |b - a|) ∧
    (∀ {p0 p1 d : ℝ} (hp0 : 0 ≤ p0) (hp01 : p0 ≤ p1) (hp1 : p1 ≤ 1)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1), 0 ≤ D_twoPt p0 p1 d) ∧
    (∀ {p0 p1 : ℝ} (hp0 : 0 ≤ p0) (hp01 : p0 ≤ p1) (hp1 : p1 ≤ 1), 0 ≤ sh_twoPt p0 p1) ∧
    (∀ {a b d c : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hc : ∀ w ∈ Set.Ioo a b, c ≤ -deriv (deriv G_kern) w), (1 / 2) * d * (1 - d) * (b - a) ^ 2 * c ≤ D_twoPt a b d) ∧
    (∀ {a b d C : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hC : ∀ w ∈ Set.Ioo a b, -deriv (deriv G_kern) w ≤ C), D_twoPt a b d ≤ (1 / 2) * d * (1 - d) * (b - a) ^ 2 * C) ∧
    (∀ {a b d M : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) (hM0 : 0 ≤ M)
    (hM : ∀ w ∈ Set.Ioo a b, -deriv (deriv G_kern) w ≤ M / Real.sqrt w), D_twoPt a b d ≤ M * d * (b - a) ^ 2 / (Real.sqrt b + Real.sqrt a)) ∧
    (∀ {d a b : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 2)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb0 : 0 < b), 0 < Kd_real d a b) ∧
    (∀ {d1 d2 a b : ℝ} (hd1_0 : 0 < d1) (hd12 : d1 ≤ d2) (hd2_1 : d2 ≤ 1 / 2)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb0 : 0 < b), Kd_real d2 a b ≤ Kd_real d1 a b) ∧
    (∀ {d r t0 : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) (_hr : 0 ≤ r) (ht0 : 0 < t0), Kd_real d (r ^ 2 * t0 ^ 2) (t0 ^ 2) = Kd_real d (r ^ 2) 1 / t0 ^ 3) ∧
    (∀ (w : ℝ), G_kern (1 - w) = 2 * b_kern w - G_kern w) ∧
    (∀ {p0 p1 d : ℝ}, let v := 1 - p1
    let z := p1 - p0
    D_twoPt p0 p1 d =
      2 * (Real.sqrt (v + d * z) - Real.sqrt v) -
      2 * (Real.sqrt p1 - Real.sqrt (p1 - d * z)) -
      (G_kern (v + d * z) - G_kern v) / 2 +
      (G_kern (p0 + d * z) - G_kern p0) / 2) ∧
    (∀ {p0 p1 d : ℝ}
    (hp0 : 0 ≤ p0) (hp01 : p0 < p1) (hp1 : p1 ≤ 1) (hd0 : 0 < d) (hd1 : d ≤ 1 / 2), let u := 1 - p0
    let v := 1 - p1
    let z := p1 - p0
    D_twoPt p0 p1 d =
      4 * d * (1 - d) * z ^ 2 * (Kd_real d v u + Kd_real d p0 p1) - D_twoPt v u d) ∧
    (∀ {p0 p1 d1 d2 : ℝ} (hp0 : 0 ≤ p0) (hp01 : p0 ≤ p1) (hp1 : p1 ≤ 1)
    (hd1_0 : 0 ≤ d1) (hd12 : d1 ≤ d2) (hd2_1 : d2 ≤ 1 / 2), D_twoPt p0 p1 d1 ≤ D_twoPt p0 p1 d2) ∧
    (∀ {p0 p1 d1 d2 : ℝ} (hp0 : 0 ≤ p0) (hp01 : p0 ≤ p1) (hp1 : p1 ≤ 1)
    (hd1_0 : 0 < d1) (hd12 : d1 ≤ d2) (hd2_1 : d2 ≤ 1 / 2), D_twoPt p0 p1 d2 / d2 ≤ D_twoPt p0 p1 d1 / d1) ∧
    (∀ {a b p1 d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbp1 : b ≤ p1) (hp1 : p1 ≤ 1)
    (hd0 : 0 < d) (hd1 : d ≤ 1 / 2), D_twoPt b p1 d ≤ D_twoPt a p1 d) ∧
    (∀ {p0 a b d : ℝ} (hp0 : 0 ≤ p0) (hp0a : p0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hd0 : 0 < d) (hd1 : d ≤ 1 / 2), D_twoPt p0 a d ≤ D_twoPt p0 b d) := by sorry

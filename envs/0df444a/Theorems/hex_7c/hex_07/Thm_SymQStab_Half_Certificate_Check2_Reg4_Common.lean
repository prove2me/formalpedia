-- Prove2me | Theorems.hex_7c.hex_07.Thm_SymQStab_Half_Certificate_Check2_Reg4_Common
-- name    : SymQStab.Half.Certificate.Check2_Reg4_Common
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T22:59:15.391587+00:00
-- url     : https://prove2.me/theorems/7c0707f1-49c1-574e-bcaf-54ebd3bf770f
-- title:
--   Interval and analytic bounds for the fourth two-point region
-- statement:
--   Interval and analytic bounds for the fourth two-point region. The conjunction records the soundness properties of this analytic stage that are used in the following steps of the half-order proof.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Check2/Reg4_Common.lean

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
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval
open YuHalf.Kernel
open YuHalf.Check2

theorem SymQStab.Half.Certificate.Check2_Reg4_Common :
    (∀ (a : B), Bmem a a.mid) ∧
    (Bmem fourL (4 * cL_real)) ∧
    (∀ {c : Bool} {t e : B} {x : ℝ} (ht : Bmem t x) (he : Bmem e x), Bmem (bsel c t e) x) ∧
    (∀ {a : B} (h : B.pos a = true), a.ok = true) ∧
    (∀ {a b : B} (h : B.lt a b = true), a.ok = true ∧ b.ok = true) ∧
    (∀ (m r : ℕ) (k : Bool), (B.mk m r k).ok = k) ∧
    (∀ (lo hi : ℕ) (k : Bool), B.fromNonnegBounds lo hi k =
      B.mk (Nat.add B.cO (Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1))
        (B.natMax
          (Nat.sub (Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1) lo)
          (Nat.sub hi (Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1)))
        k) ∧
    (∀ (lo hi : ℕ) (k : Bool), (B.fromNonnegBounds lo hi k).ok = k) ∧
    (∀ (c : Bool) (x y : B) (k : Bool) (hx : x.ok = k) (hy : y.ok = k), (bsel c x y).ok = k) ∧
    (∀ (a b : B) (k : Bool), B.mulNonnegR a b k =
      bsel (bor (Nat.beq (B.hiNat a) 0) (Nat.beq (B.hiNat b) 0))
        ⟨B.cO, 0, k⟩
        (B.fromNonnegBounds
          (Nat.shiftRight (Nat.mul (B.loNat a) (B.loNat b)) 96)
          (Nat.add (Nat.shiftRight (Nat.mul (B.hiNat a) (B.hiNat b)) 96) 1)
          k)) ∧
    (∀ {a b : B} (h : (B.add a b).ok = true), a.ok = true ∧ b.ok = true) ∧
    (∀ {a b : B} (h : (B.sub a b).ok = true), a.ok = true ∧ b.ok = true) ∧
    (∀ {a b : B} (h : (B.mul a b).ok = true), a.ok = true ∧ b.ok = true) ∧
    (∀ {a b : B} (h : (B.div a b).ok = true), a.ok = true ∧ b.ok = true) ∧
    (∀ {a b : B} (h : (B.hull a b).ok = true), a.ok = true ∧ b.ok = true) ∧
    (∀ {a : B} (h : a.absMax.ok = true), a.ok = true) ∧
    (∀ {a : B} (h : a.lowerBall.ok = true), a.ok = true) ∧
    (∀ {a : B} (h : a.upperBall.ok = true), a.ok = true) ∧
    (∀ {pLo pHi : B} (hok : (GDerivSafe pLo pHi).ok = true), pHi.ubOf < 1) ∧
    (∀ (a : B), 0 ≤ a.lbOf ↔ B.cO + a.R ≤ a.M) ∧
    (∀ {a b : B} (ha : 0 ≤ a.lbOf) (hb : 0 ≤ b.lbOf), 0 ≤ (B.add a b).lbOf) ∧
    (∀ {a b : B} (ha : 0 ≤ a.lbOf) (hb : 0 ≤ b.lbOf), 0 ≤ (B.mul a b).lbOf) ∧
    (∀ {a : B} (h : ExactPt a), a.lbOf = a.mid) ∧
    (∀ {a : B} (h : ExactPt a), a.ubOf = a.mid) ∧
    (∀ {a : B} (h : ExactPt a), a.lbOf = a.ubOf) ∧
    (∀ {a b : B} {u : ℝ} (ha : ExactPt a) (hb : ExactPt b)
    (hlo : a.lbOf ≤ u) (hhi : u ≤ b.ubOf), a.lbOf ≤ (B.midPt a b).mid ∧ (B.midPt a b).mid ≤ b.ubOf) ∧
    (∀ {b : BandSpec} (hb : b.Valid)
    {leafFn : B → B → B → B → B → B → Nat → Bool}
    {P : ℝ → ℝ → ℝ → Prop}
    {a0 b0 a1 b1 : B} {u0 u1 d : ℝ}
    (hd : 0 < d ∧ b.dLoR ≤ d ∧ d ≤ b.dHiR)
    (hEx0 : ExactPt a0 ∧ ExactPt b0)
    (hEx1 : ExactPt a1 ∧ ExactPt b1)
    (hBox0 : a0.lbOf ≤ u0 ∧ u0 ≤ b0.ubOf)
    (hBox1 : a1.lbOf ≤ u1 ∧ u1 ≤ b1.ubOf)
    (hCov : C2Cover leafFn a0 b0 a1 b1 b.dLo.toB.lowerBall b.dHi.toB.upperBall)
    (hLeaf : ∀ x0 y0 x1 y1 x2 y2 tag,
      ExactPt x0 ∧ ExactPt y0 → ExactPt x1 ∧ ExactPt y1 →
      LeafDBounds x2 y2 d →
      leafFn x0 y0 x1 y1 x2 y2 tag = true →
      Box3 x0 y0 x1 y1 x2 y2 u0 u1 d → P u0 u1 d), P u0 u1 d) ∧
    (∀ {p0 p0' p1 d : ℝ}
    (hp0 : 0 ≤ p0) (hp : p0 ≤ p0') (hp01 : p0' ≤ p1) (hp1 : p1 ≤ 1)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1), D_twoPt p0' p1 d ≤ D_twoPt p0 p1 d) ∧
    (∀ {p0 p1' p1 d : ℝ}
    (hp0 : 0 ≤ p0) (hp01 : p0 ≤ p1') (hp : p1' ≤ p1) (hp1 : p1 ≤ 1)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1), D_twoPt p0 p1' d ≤ D_twoPt p0 p1 d) ∧
    (∀ {p0 p1 d dh : ℝ}
    (hp0 : 0 ≤ p0) (hp01 : p0 ≤ p1) (hp1 : p1 ≤ 1)
    (hd0 : 0 < d) (hddh : d ≤ dh) (hdh1 : dh ≤ 1), D_twoPt p0 p1 dh / dh ≤ D_twoPt p0 p1 d / d) ∧
    (∀ {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1), HasDerivAt G_kern (deriv G_kern p) p) ∧
    (∀ {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1), HasDerivAt (deriv G_kern) (deriv (deriv G_kern) p) p) ∧
    (∀ {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1), HasDerivAt (deriv^[2] G_kern) (deriv^[3] G_kern p) p) ∧
    (∀ {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1), HasDerivAt (deriv^[3] G_kern) (deriv^[4] G_kern p) p) ∧
    (∀ {pB : B} {p : ℝ} (hp : Bmem pB p) (hp0 : 0 < p) (hp1 : p < 1), Bmem (GJet pB).2.2 (deriv (deriv G_kern) p)) ∧
    (∀ {f : ℝ → ℝ} {lo hi x y M : ℝ}
    (hx : lo ≤ x ∧ x ≤ hi) (hy : lo ≤ y ∧ y ≤ hi) (hM : 0 ≤ M)
    (hderiv : ∀ t, lo ≤ t → t ≤ hi → ∃ d : ℝ, HasDerivAt f d t ∧ |d| ≤ M), |f y - f x| ≤ M * |y - x|) ∧
    (∀ {H H₁ H₂ : ℝ → ℝ} {a b m z dh : ℝ}
    (hz : 0 < z) (hdh0 : 0 < dh) (hdh1 : dh < 1 / 2)
    (hlo : a ≤ m - z / 2) (hhi : m + z / 2 ≤ b)
    (hH₁ : ∀ x, a ≤ x → x ≤ b → HasDerivAt H (H₁ x) x)
    (hH₂ : ∀ x, a ≤ x → x ≤ b → HasDerivAt H₁ (H₂ x) x), ∃ ξ, a ≤ ξ ∧ ξ ≤ b ∧
      (H (m - (1 / 2 - dh) * z) + H (m + (1 / 2 - dh) * z) - H (m - z / 2) - H (m + z / 2)) /
        (2 * dh * z ^ 2) = (1 - dh) * (-H₂ ξ / 2)) ∧
    (∀ {H H₁ H₂ H₃ : ℝ → ℝ} {a b m h M : ℝ}
    (hh : 0 ≤ h) (hM : 0 ≤ M)
    (hlo : a ≤ m - h) (hhi : m + h ≤ b)
    (hH₁ : ∀ x, a ≤ x → x ≤ b → HasDerivAt H (H₁ x) x)
    (hH₂ : ∀ x, a ≤ x → x ≤ b → HasDerivAt H₁ (H₂ x) x)
    (hH₃ : ∀ x, a ≤ x → x ≤ b → HasDerivAt H₂ (H₃ x) x ∧ |H₃ x| ≤ M), |h * (H₁ (m + h) + H₁ (m - h)) - (H (m + h) - H (m - h))| ≤ (2 / 3) * M * h ^ 3) ∧
    (∀ {H H₁ H₂ H₃ H₄ : ℝ → ℝ} {a b m z dh M : ℝ}
    (hz : 0 < z) (hdh0 : 0 < dh) (hdh1 : dh < 1 / 2) (hM : 0 ≤ M)
    (hlo : a ≤ m - z / 2) (hhi : m + z / 2 ≤ b)
    (hH₁ : ∀ x, a ≤ x → x ≤ b → HasDerivAt H (H₁ x) x)
    (hH₂ : ∀ x, a ≤ x → x ≤ b → HasDerivAt H₁ (H₂ x) x)
    (hH₃ : ∀ x, a ≤ x → x ≤ b → HasDerivAt H₂ (H₃ x) x)
    (hH₄ : ∀ x, a ≤ x → x ≤ b → HasDerivAt H₃ (H₄ x) x ∧ |H₄ x| ≤ M), let c := 1 / 2 - dh
    let Fz := fun w =>
      (H (m - c * w) + H (m + c * w) - H (m - w / 2) - H (m + w / 2)) / (2 * dh * w ^ 2)
    ∃ dFz : ℝ, HasDerivAt Fz dFz z ∧ |dFz| ≤ (z / 24) * M) := by sorry

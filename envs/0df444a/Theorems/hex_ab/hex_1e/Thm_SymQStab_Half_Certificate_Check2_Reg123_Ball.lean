-- Prove2me | Theorems.hex_ab.hex_1e.Thm_SymQStab_Half_Certificate_Check2_Reg123_Ball
-- name    : SymQStab.Half.Certificate.Check2_Reg123_Ball
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T22:55:00.313348+00:00
-- url     : https://prove2.me/theorems/ab1e42f9-1d0c-5582-a1f8-3713db350ac2
-- title:
--   Interval arithmetic and ExactBox covers for the two-point comparison
-- statement:
--   Interval arithmetic and ExactBox covers for the two-point comparison. The conjunction records the soundness properties of this analytic stage that are used in the following steps of the half-order proof.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Check2/Reg123_Ball.lean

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

theorem SymQStab.Half.Certificate.Check2_Reg123_Ball :
    (∀ (a : B), a.lbOf ≤ a.mid) ∧
    (∀ (a : B), a.mid ≤ a.ubOf) ∧
    (∀ (a : B), Bin a a.lbOf) ∧
    (∀ (a : B), Bmem a a.lbOf) ∧
    (∀ (a : B), Bmem a a.ubOf) ∧
    (((B.cO : ℕ) : ℝ) = 2 ^ 192) ∧
    (∀ {a1 a2 b1 b2 : ℝ}
    (ha0 : 0 ≤ a1) (ha : a1 ≤ a2) (hb : b1 ≤ b2) (hb2 : 0 ≤ b2), a1 * b1 ≤ a2 * b2) ∧
    (∀ (m r : ℕ) (k : Bool), (B.mk m r k).ok = k) ∧
    (∀ (lo hi : ℕ) (k : Bool), B.fromNonnegBounds lo hi k =
      B.mk (Nat.add B.cO (Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1))
        (B.natMax
          (Nat.sub (Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1) lo)
          (Nat.sub hi (Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1)))
        k) ∧
    (∀ (lo hi : ℕ) (k : Bool), (B.fromNonnegBounds lo hi k).ok = k) ∧
    (∀ (a b : B) (k : Bool), B.mulNonnegR a b k =
      bsel (bor (Nat.beq (B.hiNat a) 0) (Nat.beq (B.hiNat b) 0))
        ⟨B.cO, 0, k⟩
        (B.fromNonnegBounds
          (Nat.shiftRight (Nat.mul (B.loNat a) (B.loNat b)) 96)
          (Nat.add (Nat.shiftRight (Nat.mul (B.hiNat a) (B.hiNat b)) 96) 1)
          k)) ∧
    (∀ (a b : B) (k : Bool), (B.mulNonnegR a b k).ok = k) ∧
    (∀ (a b : B) (k : Bool), (B.mulR a b k).ok = k) ∧
    (∀ (a b : B), (B.add a b).ok = band a.ok b.ok) ∧
    (∀ (a b : B), (B.sub a b).ok = band a.ok b.ok) ∧
    (∀ (a : B), (B.sq a).ok = a.ok) ∧
    (∀ (a b : B), (B.mul a b).ok = band a.ok b.ok) ∧
    (∀ (a b : B), (B.hull a b).ok = band a.ok b.ok) ∧
    (∀ (a b : B), (B.min a b).ok = band a.ok b.ok) ∧
    (∀ (a : B), a.upperBall.ok = a.ok) ∧
    (∀ (a : B), a.lowerBall.ok = a.ok) ∧
    (∀ (a : B), a.absMax.ok = a.ok) ∧
    (∀ {a b : B} (h : (B.mul a b).ok = true), a.ok = true ∧ b.ok = true) ∧
    (∀ {a b : B} (h : (B.div a b).ok = true), a.ok = true ∧ b.ok = true ∧ B.invV b = true) ∧
    (∀ {a : B} (h : (B.sqrt a).ok = true), a.ok = true ∧ B.sqrtV a = true) ∧
    (∀ {a : B} (h : (B.sqrtNonneg a).ok = true), a.ok = true ∧ B.sqrtNonnegV a = true) ∧
    (∀ {a : B} (h : B.pos a = true), a.ok = true) ∧
    (∀ {a : B} (h : B.nonneg a = true), a.ok = true) ∧
    (∀ {a b : B} (h : B.lt a b = true), a.ok = true ∧ b.ok = true) ∧
    (∀ {a : B} (h : B.cO + a.R ≤ a.M), 0 ≤ a.lbOf) ∧
    (∀ (lo hi : Nat) (k : Bool), 0 ≤ (B.fromNonnegBounds lo hi k).lbOf) ∧
    (∀ (a : B), 0 ≤ (B.sq a).lbOf) ∧
    (∀ {a : B} (h : BExact a), a.lbOf = a.mid) ∧
    (∀ {a : B} (h : BExact a), a.ubOf = a.mid) ∧
    (∀ {a : B} (h : BExact a), Bmem a a.mid) ∧
    (∀ {a b : B} (ha : BExact a) (hb : BExact b), BExact (B.midPt a b)) ∧
    (∀ {a b : B} (hle : a.mid ≤ b.mid), a.mid ≤ (B.midPt a b).mid ∧ (B.midPt a b).mid ≤ b.mid) ∧
    (∀ {a : B} (hok : a.ok = true), BExact a.upperBall) ∧
    (∀ {a : B} (hok : a.ok = true) (hR : a.R ≤ a.M), BExact a.lowerBall ∧ a.lowerBall.mid = a.lbOf) ∧
    (∀ {v : B} (hv : BExact v) (h0 : 0 ≤ v.mid) (h1 : v.mid ≤ 1), BExact (B.sub B.one v) ∧ (B.sub B.one v).mid = 1 - v.mid) ∧
    (BExact B.zero) ∧
    (BExact B.one) ∧
    (BExact pMid) ∧
    (BExact pQuad) ∧
    (BExact tQuad) ∧
    (BExact t1Corner) ∧
    (BExact delta1) ∧
    (BExact (B.ofRat 3 4)) ∧
    (BExact (B.ofInt 1024)) ∧
    (BExact (B.sub B.one delta1)) ∧
    (B.zero.mid = 0) ∧
    (B.one.mid = 1) ∧
    (pMid.mid = 1 / 2) ∧
    (pQuad.mid = 63 / 64) ∧
    (tQuad.mid = 1 / 8) ∧
    (t1Corner.mid = 1 / 16) ∧
    (delta1.mid = 1 / 256) ∧
    ((B.ofRat 3 4).mid = 3 / 4) ∧
    ((B.ofInt 1024).mid = 1024) ∧
    ((B.sub B.one delta1).mid = 255 / 256) ∧
    (∀ {leafFn : B → B → B → B → B → B → Nat → Bool}
    {P : ℝ → ℝ → ℝ → Prop}
    {a0 b0 a1 b1 a2 b2 : B}
    (hCov : C2Cover leafFn a0 b0 a1 b1 a2 b2)
    (hEx : BExact a0 ∧ BExact b0 ∧ BExact a1 ∧ BExact b1 ∧ BExact a2 ∧ BExact b2)
    (hLeaf : ∀ x0 y0 x1 y1 x2 y2 tag u0 u1 u2,
      leafFn x0 y0 x1 y1 x2 y2 tag = true →
      ExactSubBox a0 b0 a1 b1 a2 b2 x0 y0 x1 y1 x2 y2 u0 u1 u2 → P u0 u1 u2), ∀ u0 u1 u2,
      (a0.mid ≤ u0 ∧ u0 ≤ b0.mid) →
      (a1.mid ≤ u1 ∧ u1 ≤ b1.mid) →
      (a2.mid ≤ u2 ∧ u2 ≤ b2.mid) →
      P u0 u1 u2) ∧
    (∀ {b : BandSpec} (hb : b.Valid), BExact b.dLo.toB.lowerBall ∧
    BExact b.dHi.toB.upperBall ∧
    b.dLo.toB.lowerBall.mid ≤ b.dLoR ∧
    b.dHiR ≤ b.dHi.toB.upperBall.mid ∧
    b.dHi.toB.upperBall.mid < 1 / 16 ∧
    (0 ≤ b.dLo.toB.lowerBall.mid ∨ b.dLo.toB.lowerBall.M = B.cO - 1)) ∧
    (∀ {b : BandSpec} (hb : b.Valid) (h : 5 / 1000 ≤ b.dLoR), 4 / 1000 ≤ b.dLo.toB.lowerBall.mid) ∧
    (Bmem (KOdeArb negUlpB) 1) ∧
    (∀ {b : BandSpec} (hb : b.Valid) {dlS : B} {d : ℝ}
    (hdlEx : BExact dlS) (hdlLo : b.dLo.toB.lowerBall.mid ≤ dlS.mid)
    (hdlD : dlS.mid ≤ d) (hd0 : 0 < d) (hd1 : d ≤ 1 / 16), ∃ klo_val : ℝ, Bmem (KOdeArb dlS) klo_val ∧ 1 ≤ klo_val ∧ klo_val ≤ KOde_real d) ∧
    (∀ {b : BandSpec} (hb : b.Valid) {dlS : B} {d : ℝ}
    (hdlEx : BExact dlS) (hdlLo : b.dLo.toB.lowerBall.mid ≤ dlS.mid)
    (hdlD : dlS.mid ≤ d) (hd0 : 0 < d) (hd1 : d ≤ 1 / 16), ∃ ds2_val : ℝ, Bmem (dOverS2Arb dlS) ds2_val ∧ 1 / 4 ≤ ds2_val ∧ ds2_val ≤ dOverS2_real d) ∧
    (∀ {dl d : ℝ} (hdlD : dl ≤ d) (_hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2), dl * (1 - dl) ≤ d * (1 - d)) ∧
    (0 < fastCD0.w0Lo.lbOf ∧
    0 < fastCD0.phi1Hi.ubOf ∧
    0 < fastCD0.psiHi.ubOf ∧
    0 < fastCD0.cgHi.ubOf ∧
    0 < 4 * cL_real - (1 / 16) * fastCD0.psiHi.ubOf ∧
    fastCD0.cgHi.ubOf * (1 / 8) < 1 ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 16), fastCD0.w0Lo.lbOf ≤ w0_kern t) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 16), w0_kern t ≤ fastCD0.w0Hi.ubOf) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 16), phi1_kern t ≤ fastCD0.phi1Hi.ubOf) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 16), psi_kern t ≤ fastCD0.psiHi.ubOf) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 16), cg_kern t ≤ fastCD0.cgHi.ubOf) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 16), fastCD0.cqLo.lbOf ≤ cq_kern t)) ∧
    (0 < fastCT0Small.w0Hi.ubOf ∧
    0 < fastCT0Small.cgHi.ubOf ∧
    0 < fastCT0Small.cqLo.lbOf ∧
    0 < 1 - fastCT0Small.cgHi.ubOf * (1 / 64) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 64), w0_kern t ≤ fastCT0Small.w0Hi.ubOf) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 64), cg_kern t ≤ fastCT0Small.cgHi.ubOf) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 64), fastCT0Small.cqLo.lbOf ≤ cq_kern t)) ∧
    (0 < fastCHalf.w0Hi.ubOf ∧
    (∀ t : ℝ, 0 ≤ t → t ^ 2 ≤ 1 / 2 → w0_kern t ≤ fastCHalf.w0Hi.ubOf)) := by sorry

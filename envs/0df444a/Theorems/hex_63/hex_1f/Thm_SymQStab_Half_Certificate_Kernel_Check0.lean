-- Prove2me | Theorems.hex_63.hex_1f.Thm_SymQStab_Half_Certificate_Kernel_Check0
-- name    : SymQStab.Half.Certificate.Kernel_Check0
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T22:50:36.873095+00:00
-- url     : https://prove2.me/theorems/631fe80f-86e8-5f80-a6f2-f8d3720741b7
-- title:
--   Sound bounds for the dyadic kernel evaluator
-- statement:
--   Sound bounds for the dyadic kernel evaluator. The conjunction records the soundness properties of this analytic stage that are used in the following steps of the half-order proof.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Kernel/Check0.lean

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
open YuHalf.Cert.Check0Eval
open YuHalf.Kernel

theorem SymQStab.Half.Certificate.Kernel_Check0 :
    (allBands.length = 19) ∧
    (∀ (i : Fin 19), (allBands.get (i.cast (by rfl))).Valid) ∧
    (∀ {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 20), ∃ i : Fin 19,
      let b := allBands.get (i.cast (by rfl))
      b.dLoR ≤ d ∧ d ≤ b.dHiR) ∧
    (∀ {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 4), 0 < w0_kern t ∧ 0 < 1 - t ^ 2 * w0_kern t) ∧
    (ContinuousOn G_kern (Set.Icc 0 1)) ∧
    (StrictConcaveOn ℝ (Set.Icc 0 1) G_kern) ∧
    (∀ {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1), 0 ≤ G_kern p) ∧
    (StrictAntiOn G_deriv1 (Set.Ico 0 1)) ∧
    (StrictMonoOn fSh_real (Set.Icc 0 1)) ∧
    (∀ {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 8), 0 < gtilde_kern t) ∧
    (StrictAntiOn gtilde_kern (Set.Icc 0 (1 / 8))) ∧
    (StrictMonoOn KOde_real (Set.Icc 0 (1 / 16))) ∧
    (∀ {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 16), 1 ≤ KOde_real d) ∧
    (StrictMonoOn dOverS2_real (Set.Icc 0 (1 / 16))) ∧
    (∀ {a b : B} (h : (B.add a b).ok = true), a.ok = true) ∧
    (∀ {a b : B} (h : (B.add a b).ok = true), b.ok = true) ∧
    (∀ {pB : B} {p : ℝ} (hp : Bmem pB p) (hp0 : 0 ≤ p) (hp1 : p < 1), Bmem (GDerivPt pB) (G_deriv1 p)) ∧
    (∀ {pLoB pHiB : B} {pLo pHi p : ℝ}
    (hlo : Bmem pLoB pLo) (hhi : Bmem pHiB pHi)
    (h0 : 0 ≤ pLo) (h1 : pHi < 1) (hp : pLo ≤ p ∧ p ≤ pHi), Bmem (GDerivSafe pLoB pHiB) (G_deriv1 p)) ∧
    (∀ {pLoB pHiB : B} {pLo pHi p : ℝ}
    (hlo : Bmem pLoB pLo) (hhi : Bmem pHiB pHi)
    (h0 : 0 ≤ pLo) (h1 : pHi ≤ 1) (hp : pLo ≤ p ∧ p ≤ pHi), Bmem (GValEncl pLoB pHiB) (G_kern p)) ∧
    (∀ {p0LoB p0HiB p1LoB p1HiB : B} {p0Lo p0Hi p1Lo p1Hi p0 p1 : ℝ}
    (hp0l : Bmem p0LoB p0Lo) (hp0h : Bmem p0HiB p0Hi)
    (hp1l : Bmem p1LoB p1Lo) (hp1h : Bmem p1HiB p1Hi)
    (hdom : 0 ≤ p0Lo ∧ p0Hi ≤ 1 ∧ 0 ≤ p1Lo ∧ p1Hi ≤ 1)
    (hp0 : p0Lo ≤ p0 ∧ p0 ≤ p0Hi) (hp1 : p1Lo ≤ p1 ∧ p1 ≤ p1Hi), Bmem (shEnclNonneg p0LoB p0HiB p1LoB p1HiB) (sh_twoPt p0 p1)) ∧
    (∀ {tMaxB : B} {tMax : ℝ} {nSub : Nat}
    (ht : Bmem tMaxB tMax) (ht0 : 0 < tMax) (ht1 : tMax ≤ 3 / 4) (hn : 0 < nSub), CornerConstsSound (precomputeCornerConsts tMaxB nSub) tMax) := by sorry

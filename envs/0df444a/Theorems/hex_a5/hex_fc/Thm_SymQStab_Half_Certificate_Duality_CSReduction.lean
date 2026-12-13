-- Prove2me | Theorems.hex_a5.hex_fc.Thm_SymQStab_Half_Certificate_Duality_CSReduction
-- name    : SymQStab.Half.Certificate.Duality_CSReduction
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:54:42.802138+00:00
-- url     : https://prove2.me/theorems/a5fc56e7-5750-525e-9532-3b36119bae73
-- title:
--   Cauchy–Schwarz gluing across a coordinate
-- statement:
--   Cauchy–Schwarz gluing across a coordinate. The conjunction records the soundness properties of this analytic stage that are used in the following steps of the half-order proof.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Duality/CSReduction.lean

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
open YuHalf.Cert.KernelEval
open YuHalf.Kernel
open YuHalf.Profile
open YuHalf.Check2
open YuHalf.Duality
universe u

theorem SymQStab.Half.Certificate.Duality_CSReduction :
    (∀ {ι : Type u}, ∀ {f : (ι → Bool) → ℝ} (hf : QStab.IsBoolean f), QStab.IsBoolean (fDual f)) ∧
    (∀ {ι : Type u}, ∀ {f : (ι → Bool) → ℝ} (hm : Monotone f), Monotone (fDual f)) ∧
    (∀ {ι : Type u} [Fintype ι] [DecidableEq ι], ∀ (f : (ι → Bool) → ℝ), QStab.E (fDual f) = -QStab.E f) ∧
    (∀ {ι : Type u} [Fintype ι] [DecidableEq ι], ∀ (d : ℝ) (f : (ι → Bool) → ℝ), y_gm d (fDual f) = z_gm d f) ∧
    (∀ {ι : Type u} [Fintype ι] [DecidableEq ι], ∀ (d : ℝ) (f : (ι → Bool) → ℝ), z_gm d (fDual f) = y_gm d f) ∧
    (∀ {ι : Type u} [Fintype ι] [DecidableEq ι], ∀ {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 20)
    {f : (ι → Bool) → ℝ} (hf : QStab.IsBoolean f), 0 ≤ y_gm d f) ∧
    (∀ {ι : Type u} [Fintype ι] [DecidableEq ι], ∀ {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 20)
    {f : (ι → Bool) → ℝ} (hf : QStab.IsBoolean f), 0 ≤ z_gm d f) ∧
    (∀ {ι : Type u} [Fintype ι] [DecidableEq ι], ∀ {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 20)
    {f : (ι → Bool) → ℝ} (hf : QStab.IsBoolean f), QStab.E (fun x => QStab.Spec.D (QStab.T (1 - 2 * d) f x)) - QStab.Spec.D (1 - 2 * d) =
      (s_real d / 2) * ((y_gm d f + z_gm d f) / 2 - 1)) ∧
    (∀ {ι : Type u} [Fintype ι] [DecidableEq ι], ∀ (iB : Fin 19) {d : ℝ}
    (hd0 : 0 < d) (hd1 : d ≤ 1 / 20)
    (hdLo : (allBands.get (iB.cast (by rfl))).dLoR ≤ d)
    (hdHi : d ≤ (allBands.get (iB.cast (by rfl))).dHiR)
    {f : (ι → Bool) → ℝ} (hf : QStab.IsBoolean f) (hmono : Monotone f) (coord : ι)
    {uPlus uMinus : ℝ} (huP0 : 0 ≤ uPlus) (huM0 : 0 ≤ uMinus)
    (huP : uPlus ≤ Real.sqrt (y_gm d (QStab.Sec9.secPlus coord f) * z_gm d (QStab.Sec9.secPlus coord f)))
    (huM : uMinus ≤ Real.sqrt (y_gm d (QStab.Sec9.secMinus coord f) * z_gm d (QStab.Sec9.secMinus coord f)))
    {t1 t2 : ℝ} (ht1 : t1 ∈ Set.Ico (0 : ℝ) 1) (ht2 : t2 ∈ Set.Ico (0 : ℝ) 1)
    (hc1_1 : 0 < cs_c1 (allBands.get (iB.cast (by rfl))).alR
                       (allBands.get (iB.cast (by rfl))).muR
                       (allBands.get (iB.cast (by rfl))).lamR t1 (s_real d))
    (hc1_2 : 0 < cs_c1 (allBands.get (iB.cast (by rfl))).alR
                       (allBands.get (iB.cast (by rfl))).muR
                       (allBands.get (iB.cast (by rfl))).lamR t2 (s_real d))
    (hc2_1 : 0 < cs_c2 (allBands.get (iB.cast (by rfl))).alR
                       (allBands.get (iB.cast (by rfl))).muR
                       (allBands.get (iB.cast (by rfl))).lamR t1 (s_real d))
    (hc2_2 : 0 < cs_c2 (allBands.get (iB.cast (by rfl))).alR
                       (allBands.get (iB.cast (by rfl))).muR
                       (allBands.get (iB.cast (by rfl))).lamR t2 (s_real d)), let b := allBands.get (iB.cast (by rfl))
    let x := QStab.fc f {coord}
    let s := s_real d
    cs_A b t1 t2 s * uPlus + cs_B b t1 t2 s * uMinus + cs_C0 b t1 t2 * x ≤
      Real.sqrt (y_gm d f * z_gm d f)) ∧
    (∀ {ι : Type u} [Fintype ι] [DecidableEq ι], ∀ (iB : Fin 19) {d : ℝ}
    (hd0 : 0 < d) (hd1 : d ≤ 1 / 20)
    (hdLo : (allBands.get (iB.cast (by rfl))).dLoR ≤ d)
    (hdHi : d ≤ (allBands.get (iB.cast (by rfl))).dHiR)
    {f : (ι → Bool) → ℝ} (hf : QStab.IsBoolean f) (hmono : Monotone f) (coord : ι)
    {uPlus uMinus : ℝ} (huP0 : 0 ≤ uPlus) (huM0 : 0 ≤ uMinus)
    (huP : uPlus ≤ Real.sqrt (y_gm d (QStab.Sec9.secPlus coord f) * z_gm d (QStab.Sec9.secPlus coord f)))
    (huM : uMinus ≤ Real.sqrt (y_gm d (QStab.Sec9.secMinus coord f) * z_gm d (QStab.Sec9.secMinus coord f)))
    {t1 t2 : ℝ} (ht1 : t1 ∈ Set.Ico (0 : ℝ) 1) (ht2 : t2 ∈ Set.Ico (0 : ℝ) 1)
    (hc1_1 : 0 < cs_c1 (allBands.get (iB.cast (by rfl))).alR
                       (allBands.get (iB.cast (by rfl))).muR
                       (allBands.get (iB.cast (by rfl))).lamR
                       t1 (s_real (allBands.get (iB.cast (by rfl))).dHiR))
    (hc1_2 : 0 < cs_c1 (allBands.get (iB.cast (by rfl))).alR
                       (allBands.get (iB.cast (by rfl))).muR
                       (allBands.get (iB.cast (by rfl))).lamR
                       t2 (s_real (allBands.get (iB.cast (by rfl))).dHiR))
    (hc2_1 : 0 < cs_c2 (allBands.get (iB.cast (by rfl))).alR
                       (allBands.get (iB.cast (by rfl))).muR
                       (allBands.get (iB.cast (by rfl))).lamR
                       t1 (s_real (allBands.get (iB.cast (by rfl))).dLoR))
    (hc2_2 : 0 < cs_c2 (allBands.get (iB.cast (by rfl))).alR
                       (allBands.get (iB.cast (by rfl))).muR
                       (allBands.get (iB.cast (by rfl))).lamR
                       t2 (s_real (allBands.get (iB.cast (by rfl))).dLoR)), let b := allBands.get (iB.cast (by rfl))
    let x := QStab.fc f {coord}
    let sLo := s_real b.dLoR
    let sHi := s_real b.dHiR
    min (cs_A b t1 t2 sLo * uPlus + cs_B b t1 t2 sLo * uMinus + cs_C0 b t1 t2 * x)
        (cs_A b t1 t2 sHi * uPlus + cs_B b t1 t2 sHi * uMinus + cs_C0 b t1 t2 * x) ≤
      Real.sqrt (y_gm d f * z_gm d f)) := by sorry

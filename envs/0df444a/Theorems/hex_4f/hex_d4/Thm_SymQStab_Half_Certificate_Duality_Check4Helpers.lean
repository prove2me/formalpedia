-- Prove2me | Theorems.hex_4f.hex_d4.Thm_SymQStab_Half_Certificate_Duality_Check4Helpers
-- name    : SymQStab.Half.Certificate.Duality_Check4Helpers
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:15:38.526966+00:00
-- url     : https://prove2.me/theorems/4fd4245d-7b06-51b6-8308-2c9aeabba46e
-- title:
--   Soundness of the compact two-variable interval checker
-- statement:
--   Soundness of the compact two-variable interval checker. The conjunction records the soundness properties of this analytic stage that are used in the following steps of the half-order proof.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Duality/Check4Helpers.lean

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
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
open Classical
open Filter Topology
open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.YTable
open YuHalf.Cert.Check4Eval
open YuHalf.Kernel
open YuHalf.Profile
open YuHalf.Duality

theorem SymQStab.Half.Certificate.Duality_Check4Helpers :
    (∀ {b : BandSpec} (hb : b.Valid) (hBand : C4BandHolds b)
    {c x : ℝ} (hc0 : 1 / 512 ≤ c) (hc1 : c ≤ 1 / 2)
    (hxLo : S_iso c / 500 ≤ x)
    (hxHi : x ≤ if c ≤ 1 / 16 then 2 * c else if c ≤ 5 / 16 then c + 1 / 16 else 3 / 8), let sLo := s_real b.dLoR
    let sHi := s_real b.dHiR
    ∃ t1 ∈ Set.Ico (0 : ℝ) 1, ∃ t2 ∈ Set.Ico (0 : ℝ) 1,
      0 < cs_c1 b.alR b.muR b.lamR t1 sHi ∧
      0 < cs_c1 b.alR b.muR b.lamR t2 sHi ∧
      0 < cs_c2 b.alR b.muR b.lamR t1 sLo ∧
      0 < cs_c2 b.alR b.muR b.lamR t2 sLo ∧
      S_iso c < cs_A b t1 t2 sLo * S_iso (c + x / 2) + cs_B b t1 t2 sLo * S_iso (c - x / 2) + cs_C0 b t1 t2 * x ∧
      S_iso c < cs_A b t1 t2 sHi * S_iso (c + x / 2) + cs_B b t1 t2 sHi * S_iso (c - x / 2) + cs_C0 b t1 t2 * x) := by sorry

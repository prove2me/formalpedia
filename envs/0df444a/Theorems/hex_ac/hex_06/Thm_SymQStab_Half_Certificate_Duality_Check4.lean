-- Prove2me | Theorems.hex_ac.hex_06.Thm_SymQStab_Half_Certificate_Duality_Check4
-- name    : SymQStab.Half.Certificate.Duality_Check4
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:57:57.963247+00:00
-- url     : https://prove2.me/theorems/ac064d62-d30f-5b68-97ef-3730cf5a9a00
-- title:
--   Strict induction step for the high-correlation Gaussian comparison
-- statement:
--   Strict induction step for the high-correlation Gaussian comparison. The conjunction records the soundness properties of this analytic stage that are used in the following steps of the half-order proof.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Duality/Check4.lean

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
open YuHalf.Cert.Check4Eval
open YuHalf.Kernel
open YuHalf.Profile
open YuHalf.Duality
universe u

theorem SymQStab.Half.Certificate.Duality_Check4 :
    (∀ {ι : Type u} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ)
    (hb : QStab.IsBoolean f)
    (hmono : Monotone f)
    (hcPos : -1 < QStab.E f)
    (hcLe : QStab.E f ≤ 0)
    (coord : ι)
    (hxPos : 0 < QStab.fc f {coord})
    (hxCap : QStab.fc f {coord} ≤ QStab.Sec9.bcap (QStab.E f))
    {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 20)
    (hSubMinus : S_iso ((1 + QStab.E (QStab.Sec9.secMinus coord f)) / 2) ≤
      Real.sqrt (y_gm d (QStab.Sec9.secMinus coord f) *
                 z_gm d (QStab.Sec9.secMinus coord f)))
    (hSubPlus : S_iso ((1 + QStab.E (QStab.Sec9.secPlus coord f)) / 2) ≤
      Real.sqrt (y_gm d (QStab.Sec9.secPlus coord f) *
                 z_gm d (QStab.Sec9.secPlus coord f))), S_iso ((1 + QStab.E f) / 2) < Real.sqrt (y_gm d f * z_gm d f)) := by sorry

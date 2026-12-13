-- Prove2me | Theorems.hex_5c.hex_ce.Thm_SymQStab_Half_Certificate_C4_B1b_P06_g05
-- name    : SymQStab.Half.Certificate.C4_B1b_P06_g05
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:44:45.94128+00:00
-- url     : https://prove2.me/theorems/5cce9a31-eae8-5d44-9e6c-b85a7e1feff5
-- title:
--   Exact Check 4 witness trees for B1b P06, group 6
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B1b_P06.lean#L856-L919

import Definitions.hex_d4.hex_e0.Def_YuHalf_Cert_Data_C4_B1b_Base
import Definitions.hex_c3.hex_6d.Def_YuHalf_Cert_Check4Fast

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast
open YuHalf.Cert.Data

theorem SymQStab.Half.Certificate.C4_B1b_P06_g05 :
    (evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13710183 13710183) (.lf 14661194 15344896)) (.spT (.lf 13697433 13697433) (.lf 14654036 15337737))) (.lf 20491993 20491993)) (.spT (.spC (.spT (.lf 13684744 13684744) (.lf 14639739 15323558)) (.spT (.lf 13672116 13672116) (.lf 14632587 15309255))) (.lf 20473659 20473659))) (.spC (.spT (.lf 25922548 25922548) (.lf 27858433 29178298)) (.spT (.lf 25909849 25909849) (.lf 27844830 29164695)))) (.spT (.spC (.spT (.spC (.spT (.lf 13659549 13659549) (.lf 14618304 15297328)) (.spT (.lf 13647043 13647043) (.lf 14611160 15283039))) (.lf 20455605 20455605)) (.spT (.spC (.spT (.lf 13634596 13634596) (.lf 14596891 15267604)) (.spT (.lf 13622209 13622209) (.lf 14589753 15260466))) (.lf 20437827 20437827))) (.spC (.spT (.lf 25897458 25897458) (.lf 27844830 29156011)) (.spT (.lf 25885372 25885372) (.lf 27831241 29142421))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13609881 13609881) (.lf 14575512 15244020)) (.spT (.lf 13597612 13597612) (.lf 14561250 15229758))) (.lf 20420322 20420322)) (.spT (.spC (.spT (.lf 13585403 13585403) (.lf 14561264 15221469)) (.spT (.lf 13573251 13573251) (.lf 14547017 15207221))) (.lf 20403089 20403089))) (.spC (.spT (.lf 25873589 25873589) (.lf 27831228 29131157)) (.spT (.lf 25862104 25862104) (.lf 27817651 29117581)))) (.spT (.spC (.spT (.spC (.spT (.lf 13561158 13561158) (.lf 14534821 15194153)) (.spT (.lf 13549122 13549122) (.lf 14527724 15187056))) (.lf 20386124 20386124)) (.spT (.spC (.spT (.lf 13537144 13537144) (.lf 14515387 15171594)) (.spT (.lf 13525223 13525223) (.lf 14508309 15157440))) (.lf 20369424 20369424))) (.spC (.spT (.lf 25850917 25850917) (.lf 27820887 29109565)) (.spT (.lf 25840023 25840023) (.lf 27807302 29095981)))))) = true) := by sorry

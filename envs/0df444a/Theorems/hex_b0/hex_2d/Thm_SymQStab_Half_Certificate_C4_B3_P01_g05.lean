-- Prove2me | Theorems.hex_b0.hex_2d.Thm_SymQStab_Half_Certificate_C4_B3_P01_g05
-- name    : SymQStab.Half.Certificate.C4_B3_P01_g05
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:36:54.051185+00:00
-- url     : https://prove2.me/theorems/b02dcc50-8de1-55d1-9661-27443f59b250
-- title:
--   Exact Check 4 witness trees for B3 P01, group 6
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B3_P01.lean#L881-L934

import Definitions.hex_4b.hex_86.Def_YuHalf_Cert_Data_C4_B3_Base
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

theorem SymQStab.Half.Certificate.C4_B3_P01_g05 :
    (evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12147033 14531300) (.lf 14668116 17625356)) (.spT (.lf 12111411 14490190) (.lf 14625101 17575172))) (.lf 24675747 29742374)) (.spT (.spC (.spT (.lf 12089328 14455368) (.lf 14598433 17534725)) (.spT (.lf 12065762 14418685) (.lf 14569976 17492040))) (.lf 24692276 29689153))) (.spC (.spT (.spC (.spT (.lf 12030410 14377560) (.lf 14527287 17441910)) (.spT (.lf 12006913 14340985) (.lf 14498914 17399350))) (.lf 24619929 29632855)) (.spT (.spC (.spT (.lf 11984551 14306362) (.lf 14471910 17359030)) (.spT (.lf 11949576 14265998) (.lf 14429677 17309758))) (.lf 24559910 29541596)))) (.spC (.spC (.spT (.spC (.spT (.lf 11814079 14231807) (.lf 14401925 17269713)) (.spT (.lf 11791049 14202637) (.lf 14373851 17234621))) (.lf 24564835 29534009)) (.spT (.spC (.spT (.spC (.lf 11768048 14164071) (.lf 11768048 14164071)) (.lf 14345811 17190140)) (.spT (.spC (.lf 11801004 14079043) (.lf 11754906 14079043)) (.lf 14317806 17155134))) (.lf 24504950 29452543))) (.spC (.spT (.spC (.spT (.spC (.lf 11717097 13990606) (.lf 11717097 13990606)) (.lf 14283700 17115166)) (.spT (.spC (.lf 11694302 14010688) (.spT (.lf 11533849 11533849) (.lf 11694302 13993558))) (.lf 14255911 17073482))) (.lf 24520805 29361673)) (.spT (.spC (.spT (.spC (.spT (.lf 11514762 11514762) (.lf 11677185 13974710)) (.spT (.lf 11495765 11495765) (.lf 11660097 13951926))) (.lf 14221157 17030037)) (.spT (.spC (.spT (.lf 11476859 11476859) (.lf 11643052 13934644)) (.spT (.lf 11458042 11458042) (.lf 11631682 13911904))) (.lf 14193435 16995385))) (.lf 24461027 29356101))))) = true) := by sorry

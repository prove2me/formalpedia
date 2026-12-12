-- Prove2me | Theorems.hex_b2.hex_11.Thm_SymQStab_Half_Certificate_C4_B0b_P12_g03
-- name    : SymQStab.Half.Certificate.C4_B0b_P12_g03
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T22:13:45.520064+00:00
-- url     : https://prove2.me/theorems/b211603a-25af-5682-9d5a-c3d0a16d644f
-- title:
--   Exact Check 4 witness trees for B0b P12, group 4
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B0b_P12.lean#L841-L969

import Definitions.hex_f7.hex_7c.Def_YuHalf_Cert_Data_C4_B0b_Base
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

theorem SymQStab.Half.Certificate.C4_B0b_P12_g03 :
    (evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14984543 14984543) (.lf 16262178 16317308)) (.spT (.lf 14980095 14980095) (.lf 16262178 16317308))) (.lf 21533446 21533446)) (.spT (.spC (.spT (.lf 14975672 14975672) (.lf 16254237 16310649)) (.spT (.lf 14971276 14971276) (.lf 16246305 16302716))) (.lf 21520733 21520733))) (.spC (.spT (.lf 26774350 26774350) (.lf 29318500 29440107)) (.spT (.lf 26758544 26758544) (.lf 29318500 29425792)))) (.spT (.spC (.spT (.spC (.spT (.lf 14966906 14966906) (.lf 16246312 16301195)) (.spT (.lf 14962563 14962563) (.lf 16238383 16293266))) (.lf 21508172 21508172)) (.spT (.spC (.spT (.lf 14958245 14958245) (.lf 16238380 16293266)) (.spT (.lf 14953954 14953954) (.lf 16230455 16285341))) (.lf 21495762 21495762))) (.spC (.spT (.lf 26742925 26742925) (.lf 29289897 29403831)) (.spT (.lf 26727494 26727494) (.lf 29275595 29389530))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14949688 14949688) (.lf 16222537 16277457)) (.spT (.lf 14945449 14945449) (.lf 16222537 16277457))) (.lf 21483501 21483501)) (.spT (.spC (.spT (.lf 14941236 14941236) (.lf 16214608 16268271)) (.spT (.lf 14937048 14937048) (.lf 16214608 16268271))) (.lf 21471389 21471389))) (.spC (.spT (.lf 26712249 26712249) (.lf 29261314 29375229)) (.spT (.lf 26697189 26697189) (.lf 29261314 29360941)))) (.spT (.spC (.spT (.spC (.spT (.lf 14932886 14932886) (.lf 16206695 16259101)) (.spT (.lf 14928750 14928750) (.lf 16206695 16259101))) (.lf 21459426 21459426)) (.spT (.spC (.spT (.lf 14924640 14924640) (.lf 16198782 16253744)) (.spT (.lf 14920556 14920556) (.lf 16190876 16245838))) (.lf 21447611 21447611))) (.spC (.spT (.lf 26682315 26682315) (.lf 29232739 29332338)) (.spT (.lf 26667625 26667625) (.lf 29218472 29318072)))))) = true) ∧
    (evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14916497 14916497) (.lf 16190876 16245883)) (.spT (.lf 14912464 14912464) (.lf 16182974 16237981))) (.lf 21435944 21435944)) (.spT (.spC (.spT (.lf 14908456 14908456) (.lf 16182974 16236708)) (.spT (.lf 14904474 14904474) (.lf 16175072 16228807))) (.lf 21424425 21424425))) (.spC (.spT (.lf 26653118 26653118) (.lf 29204205 29303810)) (.spT (.lf 26638795 26638795) (.lf 29189952 29289557)))) (.spT (.spC (.spT (.spC (.spT (.lf 14900518 14900518) (.lf 16175072 16222210)) (.spT (.lf 14896586 14896586) (.lf 16167178 16222210))) (.lf 21413051 21413051)) (.spT (.spC (.spT (.lf 14892681 14892681) (.lf 16167178 16220939)) (.spT (.lf 14888800 14888800) (.lf 16159284 16213045))) (.lf 21401824 21401824))) (.spC (.spT (.lf 26624653 26624653) (.lf 29175699 29271195)) (.spT (.lf 26610693 26610693) (.lf 29161460 29256956))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14884945 14884945) (.lf 16159284 16205474)) (.spT (.lf 14881115 14881115) (.lf 16151397 16205474))) (.lf 21390742 21390742)) (.spT (.spC (.spT (.lf 14877310 14877310) (.lf 16151394 16202935)) (.spT (.lf 14873531 14873531) (.lf 16143511 16195053))) (.lf 21379806 21379806))) (.spC (.spT (.lf 26596915 26596915) (.lf 29147221 29242703)) (.spT (.lf 26583316 26583316) (.lf 29132996 29228478)))) (.spT (.spC (.spT (.spC (.spT (.lf 14869777 14869777) (.lf 16143511 16195077)) (.spT (.lf 14866047 14866047) (.lf 16135632 16187198))) (.lf 21369014 21369014)) (.spT (.spC (.spT (.lf 14862343 14862343) (.lf 16135628 16179324)) (.spT (.lf 14858664 14858664) (.lf 16127754 16179324))) (.lf 21358366 21358366))) (.spC (.spT (.lf 26569897 26569897) (.lf 29118771 29214239)) (.spT (.lf 26556658 26556658) (.lf 29104560 29200027)))))) = true) := by sorry

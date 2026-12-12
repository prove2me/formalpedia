-- Prove2me | Theorems.hex_a5.hex_7a.Thm_SymQStab_Half_Certificate_C4_B0d_P02_g04
-- name    : SymQStab.Half.Certificate.C4_B0d_P02_g04
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T22:41:34.123969+00:00
-- url     : https://prove2.me/theorems/a57a4388-cce8-533b-9435-c8ded576d719
-- title:
--   Exact Check 4 witness trees for B0d P02, group 5
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B0d_P02.lean#L816-L939

import Definitions.hex_eb.hex_5b.Def_YuHalf_Cert_Data_C4_B0d_Base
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

theorem SymQStab.Half.Certificate.C4_B0d_P02_g04 :
    (evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 16575658 16575658) (.lf 21498029 21498029)) (.spT (.lf 16531132 16531132) (.lf 21456659 21456659))) (.spT (.lf 16464980 16464980) (.lf 21395230 21395230))) (.spC (.spC (.spT (.lf 26420399 26420399) (.lf 28181347 29578711)) (.spT (.lf 26382186 26382186) (.lf 28140106 29537470))) (.spT (.lf 26325481 26325481) (.lf 28071371 29482482)))) (.spT (.spC (.spT (.lf 16377943 16377943) (.lf 21314473 21314473)) (.spT (.lf 16292213 16292213) (.lf 21235000 21235000))) (.spC (.spT (.lf 26251003 26251003) (.lf 28025108 29403595)) (.spT (.lf 26177788 26177788) (.lf 27942842 29321329))))) (.spC (.spT (.spC (.spT (.lf 16207760 16207760) (.lf 21156783 21156783)) (.spT (.lf 16124557 16124557) (.lf 21079794 21079794))) (.spC (.spT (.lf 26105806 26105806) (.lf 27888821 29265384)) (.spT (.lf 26035030 26035030) (.lf 27820734 29183678)))) (.spT (.spC (.spT (.lf 16042575 16042575) (.lf 21004005 21004005)) (.spT (.lf 15961788 15961788) (.lf 20929390 20929390))) (.spC (.spT (.lf 25965434 25965434) (.lf 27780040 29105572)) (.spT (.lf 25896991 25896991) (.lf 27698812 29051420)))))) (.spC (.spC (.spT (.spC (.spT (.lf 15523929 16227097) (.lf 20855924 20855924)) (.spT (.lf 15428618 16123605) (.lf 20783581 20783581))) (.spC (.spT (.lf 25829676 25829676) (.lf 27625792 28977270)) (.spT (.lf 25763464 25763464) (.lf 27571783 28923261)))) (.spT (.spC (.spT (.lf 15368438 16051989) (.lf 20712338 20712338)) (.spT (.spC (.lf 15308522 15992615) (.lf 15308522 15992615)) (.lf 20642172 20642172))) (.spC (.spT (.lf 25698332 25698332) (.lf 27523268 28853660)) (.spT (.lf 25634256 25634256) (.lf 27456367 28800139))))) (.spC (.spT (.spC (.spT (.spC (.lf 15248868 15926323) (.lf 15248868 15926323)) (.lf 20573059 20573059)) (.spT (.spC (.lf 15189302 15858671) (.lf 15189302 15858671)) (.lf 20504977 20504977))) (.spC (.spT (.lf 25571214 25571214) (.lf 27410698 28718117)) (.spT (.lf 25509184 25509184) (.lf 27343973 28664736)))) (.spT (.spC (.spT (.spC (.lf 15060095 15765782) (.lf 15060095 15765782)) (.lf 20437905 20437905)) (.spT (.spC (.lf 15001439 15698994) (.lf 14994114 15677019)) (.lf 20371822 20371822))) (.spC (.spT (.lf 25448144 25448144) (.lf 27284941 28604200)) (.spT (.lf 25388074 25388074) (.lf 27231703 28537651))))))) = true) ∧
    (evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.lf 14944310 15605111) (.spT (.lf 14010901 14010901) (.lf 14922419 15597814))) (.lf 20306708 20306708)) (.spT (.spC (.lf 14859382 15546005) (.spT (.lf 13939506 13939506) (.lf 14859382 15531494))) (.lf 20242543 20242543))) (.spC (.spT (.lf 25328954 25328954) (.lf 27180982 28477596)) (.spT (.lf 25270764 25270764) (.lf 27127998 28424612)))) (.spT (.spC (.spT (.spC (.spT (.lf 13904165 13904165) (.lf 14825983 15490121)) (.spT (.lf 13869059 13869059) (.lf 14796997 15461136))) (.lf 20179307 20179307)) (.spT (.spC (.spT (.lf 13834185 13834185) (.lf 14758592 15423133)) (.spT (.lf 13799540 13799540) (.lf 14729851 15387207))) (.lf 20116982 20116982))) (.spC (.spT (.lf 25213486 25213486) (.lf 27082320 28369214)) (.spT (.lf 25157100 25157100) (.lf 27029425 28316319))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13765124 13765124) (.lf 14686401 15352837)) (.spT (.lf 13730933 13730933) (.lf 14657772 15317051))) (.lf 20055549 20055549)) (.spT (.spC (.spT (.lf 13696964 13696964) (.lf 14629144 15286349)) (.spT (.lf 13663217 13663217) (.lf 14593463 15250669))) (.lf 19994992 19994992))) (.spC (.spT (.lf 25101589 25101589) (.lf 26976063 28261435)) (.spT (.lf 25046935 25046935) (.lf 26923478 28208850)))) (.spT (.spC (.spT (.spC (.spT (.lf 13629689 13629689) (.lf 14562765 15216556)) (.spT (.lf 13596377 13596377) (.lf 14527229 15181020))) (.lf 19935292 19935292)) (.spT (.spC (.spT (.lf 13563280 13563280) (.lf 14496220 15153076)) (.spT (.lf 13530396 13530396) (.lf 14468018 15117823))) (.lf 19876433 19876433))) (.spC (.spT (.lf 24993121 24993121) (.lf 26878024 28160362)) (.spT (.lf 24940131 24940131) (.lf 26838614 28094677)))))) = true) := by sorry

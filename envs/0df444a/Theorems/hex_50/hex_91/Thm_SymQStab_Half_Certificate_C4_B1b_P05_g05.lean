-- Prove2me | Theorems.hex_50.hex_91.Thm_SymQStab_Half_Certificate_C4_B1b_P05_g05
-- name    : SymQStab.Half.Certificate.C4_B1b_P05_g05
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:45:33.194207+00:00
-- url     : https://prove2.me/theorems/509184fe-fed7-550b-b668-eb9acdbe9f76
-- title:
--   Exact Check 4 witness trees for B1b P05, group 6
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B1b_P05.lean#L811-L939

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

theorem SymQStab.Half.Certificate.C4_B1b_P05_g05 :
    (evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12856587 12856587) (.lf 13641340 14514082)) (.spT (.lf 12846260 12846260) (.lf 13634673 14507414))) (.lf 19252682 19252682)) (.spT (.spC (.spT (.lf 12835963 12835963) (.lf 13628018 14493053)) (.spT (.lf 12825697 12825697) (.lf 13621358 14486392))) (.lf 19233856 19233856))) (.spC (.spT (.lf 24373691 24373691) (.lf 25983916 27668397)) (.spT (.lf 24356280 24356280) (.lf 25971235 27655716)))) (.spT (.spC (.spT (.spC (.spT (.lf 12815461 12815461) (.lf 13610645 14473948)) (.spT (.lf 12805255 12805255) (.lf 13597341 14460643))) (.lf 19215169 19215169)) (.spT (.spC (.spT (.lf 12795079 12795079) (.lf 13590714 14454175)) (.spT (.lf 12784933 12784933) (.lf 13584069 14440883))) (.lf 19196620 19196620))) (.spC (.spT (.lf 24339022 24339022) (.lf 25958554 27640144)) (.spT (.lf 24321915 24321915) (.lf 25933228 27614819))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12774817 12774817) (.lf 13573331 14429711)) (.spT (.lf 12764730 12764730) (.lf 13560050 14416430))) (.lf 19178208 19178208)) (.spT (.spC (.spT (.lf 12754674 12754674) (.lf 13553487 14410103)) (.spT (.lf 12744646 12744646) (.lf 13540226 14396841))) (.lf 19159930 19159930))) (.spC (.spT (.lf 24304958 24304958) (.lf 25923599 27596690)) (.spT (.lf 24288150 24288150) (.lf 25910941 27584032)))) (.spT (.spC (.spT (.spC (.spT (.lf 12734649 12734649) (.lf 13540251 14388293)) (.spT (.lf 12724680 12724680) (.lf 13527003 14381668))) (.lf 19141788 19141788)) (.spT (.spC (.spT (.lf 12714740 12714740) (.lf 13517398 14360872)) (.spT (.lf 12704830 12704830) (.lf 13517398 14360872))) (.lf 19123778 19123778))) (.spC (.spT (.lf 24271489 24271489) (.lf 25898283 27560815)) (.spT (.lf 24254975 24254975) (.lf 25885637 27548170)))))) = true) ∧
    (evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12694948 12694948) (.lf 13502606 14346264)) (.spT (.lf 12685096 12685096) (.lf 13489445 14333103))) (.lf 19105901 19105901)) (.spT (.spC (.spT (.lf 12675272 12675272) (.lf 13482875 14326773)) (.spT (.lf 12665476 12665476) (.lf 13469733 14313631))) (.lf 19088155 19088155))) (.spC (.spT (.lf 24238607 24238607) (.lf 25873102 27524949)) (.spT (.lf 24222383 24222383) (.lf 25860475 27512321)))) (.spT (.spC (.spT (.spC (.spT (.lf 12655709 12655709) (.lf 13463143 14310517)) (.spT (.lf 12645970 12645970) (.lf 13463143 14297382))) (.lf 19070540 19070540)) (.spT (.spC (.spT (.lf 12636260 12636260) (.lf 13450021 14283213)) (.spT (.lf 12626578 12626578) (.lf 13436900 14276652))) (.lf 19053054 19053054))) (.spC (.spT (.lf 24206303 24206303) (.lf 25847848 27489012)) (.spT (.lf 24190365 24190365) (.lf 25835239 27476404))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12616923 12616923) (.lf 13430326 14262268)) (.spT (.lf 12607297 12607297) (.lf 13423774 14255717))) (.lf 19035696 19035696)) (.spT (.spC (.spT (.lf 12597699 12597699) (.lf 13417223 14246167)) (.spT (.lf 12588128 12588128) (.lf 13404133 14233077))) (.lf 19018466 19018466))) (.spC (.spT (.lf 24174568 24174568) (.lf 25812941 27453622)) (.spT (.lf 24158911 24158911) (.lf 25812941 27441012)))) (.spT (.spC (.spT (.spC (.spT (.lf 12578584 12578584) (.lf 13391043 14224726)) (.spT (.lf 12569069 12569069) (.lf 13384504 14211649))) (.lf 19001362 19001362)) (.spT (.spC (.spT (.lf 12559580 12559580) (.lf 13377972 14205273)) (.spT (.lf 12550119 12550119) (.lf 13364908 14192208))) (.lf 18984384 18984384))) (.spC (.spT (.lf 24143393 24143393) (.lf 25787739 27417765)) (.spT (.lf 24128014 24128014) (.lf 25775147 27405173)))))) = true) := by sorry

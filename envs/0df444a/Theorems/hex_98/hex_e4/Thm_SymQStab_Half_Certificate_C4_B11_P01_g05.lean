-- Prove2me | Theorems.hex_98.hex_e4.Thm_SymQStab_Half_Certificate_C4_B11_P01_g05
-- name    : SymQStab.Half.Certificate.C4_B11_P01_g05
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:37:35.910507+00:00
-- url     : https://prove2.me/theorems/98e4795b-5495-590d-9632-45a8c9282175
-- title:
--   Exact Check 4 witness trees for B11 P01, group 6
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B11_P01.lean#L846-L929

import Definitions.hex_b6.hex_bf.Def_YuHalf_Cert_Data_C4_B11_Base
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

theorem SymQStab.Half.Certificate.C4_B11_P01_g05 :
    (evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12850973 19401693) (.lf 14953859 22556023)) (.spT (.lf 12838460 19361083) (.lf 14939298 22512341))) (.lf 19085027 28789176)) (.spT (.spC (.spT (.lf 12825898 19326913) (.lf 14924681 22475088)) (.spT (.lf 12800920 19274914) (.lf 14895616 22416958))) (.lf 19047787 28696078))) (.spC (.spT (.spC (.spT (.lf 12788444 19234789) (.lf 14881098 22373771)) (.spT (.lf 12775967 19194297) (.lf 14866580 22330217))) (.lf 19029222 28603216)) (.spT (.spC (.spT (.lf 12757265 19152489) (.lf 14844817 22283818)) (.spT (.lf 12744812 19112076) (.lf 14830327 22240349))) (.lf 18992092 28501108)))) (.spC (.spC (.spT (.spC (.spT (.lf 12726073 19072090) (.lf 14808522 22195762)) (.spT (.lf 12713645 19024525) (.lf 14794060 22145147))) (.lf 18954908 28408110)) (.spT (.spC (.spT (.lf 12695022 18988033) (.lf 14772389 22104084)) (.spT (.lf 12688814 18953438) (.lf 14765165 22067965))) (.lf 18936397 28324813))) (.spC (.spT (.spC (.spT (.lf 12664055 18908225) (.lf 14736355 22016675)) (.spT (.lf 12651664 18868010) (.lf 14721936 21973418))) (.lf 18899448 28232476)) (.spT (.spC (.spT (.lf 12643852 18828072) (.lf 14712846 21931563)) (.spT (.lf 12619229 18791138) (.lf 14684194 21888585))) (.lf 18871790 28140283))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12607271 18757840) (.lf 14670279 21852352)) (.spT (.lf 12594983 18710812) (.lf 14655980 21802307))) (.lf 18835530 28049143)) (.spT (.spC (.spT (.lf 12576542 18668253) (.lf 14634522 21755222)) (.spT (.lf 12564272 18635570) (.lf 14620244 21719528))) (.lf 18807952 27957217))) (.spC (.spT (.spC (.spT (.lf 12552026 18599840) (.lf 14605994 21680792)) (.spT (.lf 12539769 18560058) (.lf 14591731 21638001))) (.lf 18789621 27883874)) (.spT (.spC (.spT (.lf 12537617 18528295) (.lf 14589227 21605710)) (.spT (.lf 12513272 18491777) (.lf 14560898 21563217))) (.lf 18752958 27792217)))) (.spC (.spC (.spT (.spC (.spT (.lf 12492124 18443792) (.lf 14536290 21510040)) (.spT (.lf 12479841 18418220) (.lf 14521997 21481454))) (.lf 18734519 27700184)) (.spT (.spC (.spT (.lf 12366554 18277405) (.lf 14522192 21454135)) (.spT (.lf 12455490 18339817) (.lf 14493661 21397073))) (.lf 18697964 27617935))) (.spC (.spT (.spC (.spT (.lf 12330194 18196324) (.lf 14479494 21363713)) (.spT (.lf 12318058 18156687) (.lf 14465242 21320959))) (.lf 18679687 27535740)) (.spT (.spC (.spT (.lf 12306090 18117305) (.lf 14451189 21278503)) (.spT (.lf 12287913 18086398) (.lf 14429843 21242926))) (.lf 18652351 27462843)))))) = true) := by sorry

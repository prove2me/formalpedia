-- Prove2me | Theorems.hex_87.hex_8e.Thm_SymQStab_Half_Certificate_C4_B1a_P07_g04
-- name    : SymQStab.Half.Certificate.C4_B1a_P07_g04
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:36:10.724799+00:00
-- url     : https://prove2.me/theorems/878ece07-4a3b-5dab-bf9c-5aac2f534f82
-- title:
--   Exact Check 4 witness trees for B1a P07, group 5
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B1a_P07.lean#L736-L849

import Definitions.hex_eb.hex_86.Def_YuHalf_Cert_Data_C4_B1a_Base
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

theorem SymQStab.Half.Certificate.C4_B1a_P07_g04 :
    (evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13582510 13582510) (.lf 14648949 15138168)) (.spT (.lf 13569879 13569879) (.lf 14641796 15123862))) (.lf 20301166 20301166)) (.spT (.spC (.spT (.lf 13557308 13557308) (.lf 14627512 15115538)) (.spT (.lf 13544798 13544798) (.lf 14620366 15101246))) (.lf 20283003 20283003))) (.spC (.spT (.lf 25681150 25681150) (.lf 27835165 28784427)) (.spT (.lf 25668570 25668570) (.lf 27821574 28770835)))) (.spT (.spC (.spT (.spC (.spT (.lf 13532348 13532348) (.lf 14606095 15091803)) (.spT (.lf 13519958 13519958) (.lf 14598956 15077525))) (.lf 20265117 20265117)) (.spT (.spC (.spT (.lf 13507627 13507627) (.lf 14586671 15058200)) (.spT (.lf 13495355 13495355) (.lf 14572440 15051085))) (.lf 20247504 20247504))) (.spC (.spT (.lf 25656294 25656294) (.lf 27821574 28759645)) (.spT (.lf 25644321 25644321) (.lf 27807996 28746066))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13483142 13483142) (.lf 14567147 15033897)) (.spT (.lf 13470988 13470988) (.lf 14552963 15026805))) (.lf 20230163 20230163)) (.spT (.spC (.spT (.lf 13458892 13458892) (.lf 14545822 15018423)) (.spT (.lf 13446853 13446853) (.lf 14538737 15004253))) (.lf 20213090 20213090))) (.spC (.spT (.lf 25632647 25632647) (.lf 27797637 28735544)) (.spT (.lf 25621270 25621270) (.lf 27797637 28721958)))) (.spT (.spC (.spT (.spC (.spT (.lf 13434873 13434873) (.lf 14528191 14994773)) (.spT (.lf 13422949 13422949) (.lf 14514044 14980626))) (.lf 20196283 20196283)) (.spT (.spC (.spT (.lf 13411083 13411083) (.lf 14499908 14965248)) (.spT (.lf 13399273 13399273) (.lf 14492839 14958178))) (.lf 20179739 20179739))) (.spC (.spT (.lf 25610186 25610186) (.lf 27800787 28713867)) (.spT (.lf 25599394 25599394) (.lf 27800787 28713867)))))) = true) ∧
    (evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39786293 39786293) (.lf 50024001 50024001)) (.spT (.lf 39759099 39759099) (.lf 50004077 50004077))) (.spT (.lf 39719606 39719606) (.lf 49975655 49975655))) (.spC (.spT (.lf 39669323 39669323) (.lf 49940437 49940437)) (.spT (.lf 39621691 39621691) (.lf 49908207 49908207)))) (.spC (.spC (.spT (.lf 39576640 39576640) (.lf 49878891 49878891)) (.spT (.lf 39534105 39534105) (.lf 49852416 49852416))) (.spC (.spT (.lf 39494023 39494023) (.lf 49828712 49828712)) (.spT (.lf 39456334 39456334) (.lf 49807714 49807714))))) (.spC (.spC (.spC (.spT (.lf 39420980 39420980) (.lf 49789356 49789356)) (.spT (.lf 39387904 39387904) (.lf 49773578 49773578))) (.spC (.spT (.lf 39357053 39357053) (.lf 49760321 49760321)) (.spT (.lf 39328376 39328376) (.lf 49749527 49749527)))) (.spC (.spC (.spT (.lf 39301823 39301823) (.lf 49741143 49741143)) (.spT (.lf 39277347 39277347) (.lf 49735115 49735115))) (.spC (.spT (.lf 39254900 39254900) (.lf 49731394 49731394)) (.spT (.lf 39234439 39234439) (.lf 49729930 49729930)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39215922 39215922) (.lf 49730678 49730678)) (.spT (.lf 39199307 39199307) (.lf 49733591 49733591))) (.spC (.spT (.lf 39184554 39184554) (.lf 49738628 49738628)) (.spT (.lf 39171627 39171627) (.lf 49745745 49745745)))) (.spC (.spC (.spT (.lf 39160487 39160487) (.lf 49754903 49754903)) (.spT (.lf 39151101 39151101) (.lf 49766064 49766064))) (.spC (.spT (.lf 39143432 39143432) (.lf 49779190 49779190)) (.spT (.lf 39137450 39137450) (.lf 49794245 49794245))))) (.spC (.spC (.spC (.spT (.lf 39133121 39133121) (.lf 49811195 49811195)) (.spT (.lf 39130416 39130416) (.lf 49830006 49830006))) (.spC (.spT (.lf 39129304 39129304) (.lf 49850647 49850647)) (.spT (.lf 39129758 39129758) (.lf 49873085 49873085)))) (.spC (.spC (.spT (.lf 39131750 39131750) (.lf 49897293 49897293)) (.spT (.lf 39135253 39135253) (.lf 49923240 49923240))) (.spC (.spT (.lf 39140242 39140242) (.lf 49950899 49950899)) (.spT (.lf 39146692 39146692) (.lf 49980243 49980243))))))) = true) := by sorry

-- Prove2me | Theorems.hex_cb.hex_18.Thm_SymQStab_Half_Certificate_C4_B4_P02_g05
-- name    : SymQStab.Half.Certificate.C4_B4_P02_g05
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:48:21.96901+00:00
-- url     : https://prove2.me/theorems/cb18b782-8bda-519e-ac07-4df685e97654
-- title:
--   Exact Check 4 witness trees for B4 P02, group 6
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B4_P02.lean#L796-L909

import Definitions.hex_6f.hex_03.Def_YuHalf_Cert_Data_C4_B4_Base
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

theorem SymQStab.Half.Certificate.C4_B4_P02_g05 :
    (evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10895878 10895878) (.lf 10769456 13169441)) (.spT (.lf 10882246 10882246) (.lf 10758939 13153665))) (.lf 17815680 17815680)) (.spT (.spC (.spT (.lf 10868670 10868670) (.lf 10743214 13136655)) (.spT (.lf 10855147 10855147) (.lf 10737966 13120910))) (.lf 17787319 17787319))) (.spC (.lf 22810953 27977509) (.lf 22810953 27977509))) (.spT (.spC (.spT (.spC (.spT (.lf 10841679 10841679) (.lf 10721664 13105326)) (.spT (.lf 10828264 10828264) (.lf 10711193 13089620))) (.lf 17759222 17759222)) (.spT (.spC (.spT (.lf 10814903 10814903) (.lf 10700672 13071972)) (.spT (.lf 10801595 10801595) (.lf 10690212 13056282))) (.lf 17731386 17731386))) (.spC (.lf 22766444 27895634) (.spT (.lf 23269901 23269901) (.lf 22833143 27917867))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10788340 10788340) (.lf 10681264 13043566)) (.spT (.lf 10775138 10775138) (.lf 10665655 13027958))) (.lf 17703809 17703809)) (.spT (.spC (.spT (.lf 10761987 10761987) (.lf 10660523 13011129)) (.spT (.lf 10748889 10748889) (.lf 10644945 12995551))) (.lf 17676488 17676488))) (.spC (.lf 22710938 27811045) (.spT (.lf 23213332 23213332) (.lf 22777474 27833224)))) (.spT (.spC (.spT (.spC (.spT (.lf 10735843 10735843) (.lf 10638793 12982900)) (.spT (.lf 10722847 10722847) (.lf 10628383 12962081))) (.lf 17649419 17649419)) (.spT (.spC (.spT (.lf 10709903 10709903) (.lf 10618990 12952849)) (.spT (.lf 10697010 10697010) (.lf 10608640 12937325))) (.lf 17622600 17622600))) (.spC (.spT (.lf 23185483 23185483) (.lf 22773106 27799681)) (.spT (.lf 23157920 23157920) (.lf 22750845 27777420)))))) = true) ∧
    (evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spC (.spT (.lf 46487409 46487409) (.lf 46460324 57418638)) (.spT (.lf 46325347 46325347) (.lf 46279192 57214864))) (.spT (.lf 46087253 46087253) (.lf 46053703 56989442))) (.spC (.spT (.lf 45778818 45778818) (.lf 45719889 56633357)) (.spT (.lf 45480284 45480284) (.lf 45342405 56211464)))) (.spC (.spC (.spT (.lf 45191228 45191228) (.lf 45075954 55943469)) (.spT (.lf 44911250 44911250) (.lf 44768418 55635933))) (.spC (.spT (.lf 44639971 44639971) (.lf 44507706 55375050)) (.spT (.lf 44377036 44377036) (.lf 44248437 55115782))))) (.spC (.spC (.spC (.spT (.lf 44122106 44122106) (.lf 43881408 54683180)) (.spT (.lf 43874862 43874862) (.lf 43646291 54469438))) (.spC (.spT (.lf 43635002 43635002) (.lf 43286694 54025088)) (.spT (.lf 43402240 43402240) (.lf 43054763 53793158)))) (.spC (.spC (.spT (.lf 43176303 43176303) (.lf 42801717 53539579)) (.spT (.lf 42956935 42956935) (.lf 42447467 53101977))) (.spC (.spT (.lf 42743888 42743888) (.lf 42345297 53083160)) (.spT (.lf 42536932 42536932) (.lf 42056392 52752982)))))) (.spC (.spC (.spC (.spC (.spT (.lf 42335845 42335845) (.lf 41857007 52557846)) (.spT (.lf 42140415 42140415) (.lf 41571155 52231157))) (.spC (.spT (.lf 41950443 41950443) (.lf 41511235 52252514)) (.spT (.lf 41765737 41765737) (.lf 41229120 51930097)))) (.spC (.spC (.spT (.lf 41586115 41586115) (.lf 40987490 51647544)) (.spT (.lf 41411404 41411404) (.lf 40867409 51587503))) (.spC (.spT (.lf 41241437 41241437) (.lf 40629265 51329462)) (.spT (.lf 41076056 41076056) (.lf 40392129 51052804))))) (.spC (.spC (.spC (.spT (.lf 40915109 40915109) (.lf 40220130 50878653)) (.spT (.lf 40758453 40758453) (.lf 40043726 50721849))) (.spC (.spT (.lf 40605949 40605949) (.lf 39926838 50546217)) (.spT (.lf 40457465 40457465) (.lf 39810092 50351642)))) (.spC (.spC (.spT (.lf 40312873 40312873) (.lf 39674133 50138114)) (.spT (.lf 40172053 40172053) (.lf 39577319 49963850))) (.spC (.spT (.lf 40034888 40034888) (.lf 39461821 49771278)) (.spT (.lf 39901266 39901266) (.lf 39346323 49578781))))))) = true) := by sorry

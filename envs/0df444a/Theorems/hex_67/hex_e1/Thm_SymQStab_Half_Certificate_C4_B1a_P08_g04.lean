-- Prove2me | Theorems.hex_67.hex_e1.Thm_SymQStab_Half_Certificate_C4_B1a_P08_g04
-- name    : SymQStab.Half.Certificate.C4_B1a_P08_g04
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:17:01.782358+00:00
-- url     : https://prove2.me/theorems/67e1adeb-f643-5911-a9f5-8bd56571ae66
-- title:
--   Exact Check 4 witness trees for B1a P08, group 5
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B1a_P08.lean#L836-L964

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

theorem SymQStab.Half.Certificate.C4_B1a_P08_g04 :
    (evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15353415 15353415) (.lf 16572387 16919275)) (.spT (.lf 15344216 15344216) (.lf 16564323 16911211))) (.lf 22495140 22495140)) (.spT (.spC (.spT (.lf 15335056 15335056) (.lf 16556211 16903225)) (.spT (.lf 15325935 15325935) (.lf 16540114 16887127))) (.lf 22468291 22468291))) (.spC (.spT (.lf 28212203 28212203) (.lf 30667660 31319990)) (.spT (.lf 28178530 28178530) (.lf 30637711 31290041)))) (.spT (.spC (.spT (.spC (.spT (.lf 15316853 15316853) (.lf 16540027 16877938)) (.spT (.lf 15307809 15307809) (.lf 16523945 16869897))) (.lf 22441669 22441669)) (.spT (.spC (.spT (.lf 15298804 15298804) (.lf 16515873 16860504)) (.spT (.lf 15289837 15289837) (.lf 16499807 16844438))) (.lf 22415272 22415272))) (.spC (.spT (.lf 28145143 28145143) (.lf 30607820 31247748)) (.spT (.lf 28112038 28112038) (.lf 30577930 31217857))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15280908 15280908) (.lf 16499729 16838671)) (.spT (.lf 15272017 15272017) (.lf 16483678 16822620))) (.lf 22389100 22389100)) (.spT (.spC (.spT (.lf 15263164 15263164) (.lf 16475630 16814634)) (.spT (.lf 15254349 15254349) (.lf 16467612 16806617))) (.lf 22363150 22363150))) (.spC (.spT (.lf 28079214 28079214) (.lf 30533182 31182773)) (.spT (.lf 28046669 28046669) (.lf 30488433 31138024)))) (.spT (.spC (.spT (.spC (.spT (.lf 15245571 15245571) (.lf 16459525 16794685)) (.spT (.lf 15236831 15236831) (.lf 16451515 16786676))) (.lf 22337422 22337422)) (.spT (.spC (.spT (.lf 15228129 15228129) (.lf 16443482 16778698)) (.spT (.lf 15219463 15219463) (.lf 16435480 16762694))) (.lf 22311912 22311912))) (.spC (.spT (.lf 28014401 28014401) (.lf 30458718 31095912)) (.spT (.lf 27982409 27982409) (.lf 30428944 31066138)))))) = true) ∧
    (evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15210835 15210835) (.lf 16419445 16755557)) (.spT (.lf 15202243 15202243) (.lf 16419445 16747563))) (.lf 22286621 22286621)) (.spT (.spC (.spT (.lf 15193689 15193689) (.lf 16411428 16733012)) (.spT (.lf 15185171 15185171) (.lf 16395463 16725030))) (.lf 22261546 22261546))) (.spC (.spT (.lf 27950690 27950690) (.lf 30399429 31014330)) (.spT (.lf 27919242 27919242) (.lf 30369742 30984643)))) (.spT (.spC (.spT (.spC (.spT (.lf 15176690 15176690) (.lf 16395401 16719251)) (.spT (.lf 15168246 15168246) (.lf 16379452 16703302))) (.lf 22236686 22236686)) (.spT (.spC (.spT (.lf 15159837 15159837) (.lf 16371455 16695359)) (.spT (.lf 15151465 15151465) (.lf 16363488 16687392))) (.lf 22212040 22212040))) (.spC (.spT (.lf 27888064 27888064) (.lf 30346918 30949859)) (.spT (.lf 27857155 27857155) (.lf 30302594 30920310))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15143130 15143130) (.lf 16355436 16679699)) (.spT (.lf 15134830 15134830) (.lf 16347481 16663789))) (.lf 22187606 22187606)) (.spT (.spC (.spT (.lf 15126566 15126566) (.lf 16339526 16655834)) (.spT (.lf 15118338 15118338) (.lf 16339526 16655834))) (.lf 22163383 22163383))) (.spC (.spT (.lf 27826511 27826511) (.lf 30266164 30882682)) (.spT (.lf 27796132 27796132) (.lf 30251378 30838325)))) (.spT (.spC (.spT (.spC (.spT (.lf 15110145 15110145) (.lf 16323546 16638305)) (.spT (.lf 15101989 15101989) (.lf 16315603 16630361))) (.lf 22139369 22139369)) (.spT (.spC (.spT (.lf 15093867 15093867) (.lf 16307582 16617269)) (.spT (.lf 15085781 15085781) (.lf 16299654 16609341))) (.lf 22115564 22115564))) (.spC (.spT (.lf 27766015 27766015) (.lf 30213904 30807045)) (.spT (.lf 27736160 27736160) (.lf 30169753 30777611)))))) = true) := by sorry

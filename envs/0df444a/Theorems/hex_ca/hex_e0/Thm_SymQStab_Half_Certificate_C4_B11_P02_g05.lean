-- Prove2me | Theorems.hex_ca.hex_e0.Thm_SymQStab_Half_Certificate_C4_B11_P02_g05
-- name    : SymQStab.Half.Certificate.C4_B11_P02_g05
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:20:45.541957+00:00
-- url     : https://prove2.me/theorems/cae022cf-eb92-5955-b323-a442bc50ab50
-- title:
--   Exact Check 4 witness trees for B11 P02, group 6
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B11_P02.lean#L786-L854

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

theorem SymQStab.Half.Certificate.C4_B11_P02_g05 :
    (evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 36751247 47718885) (.lf 41629731 53898298)) (.spT (.lf 36823097 47503176) (.lf 41711119 53857605))) (.spC (.spT (.lf 36877143 47514296) (.lf 41772339 53796464)) (.spT (.lf 36931189 47464276) (.lf 41833559 53755651)))) (.spC (.spC (.spT (.lf 36985287 47414147) (.lf 41894839 53714738)) (.spT (.lf 37039492 47363980) (.lf 41956238 53673805))) (.spC (.spT (.lf 37093855 47313686) (.lf 42017818 53632772)) (.spT (.lf 37148218 47263372) (.lf 42079397 53591719))))) (.spC (.spC (.spC (.spT (.lf 37220875 47230325) (.lf 42161699 53571049)) (.spT (.lf 37275451 47221048) (.lf 42223520 53529835))) (.spC (.spT (.lf 37265697 47146762) (.lf 42306068 53509198)) (.spT (.lf 37361687 47137478) (.lf 42368070 53467863)))) (.spC (.spC (.spT (.lf 37393124 47063054) (.lf 42450730 53447246)) (.spT (.lf 37447952 47032945) (.lf 42512975 53426498))) (.spC (.spT (.lf 37521111 47062154) (.lf 42596028 53385002)) (.spT (.lf 37594430 47049799) (.lf 42679264 53385002)))))) (.spC (.spC (.spC (.spC (.spT (.lf 37666453 47014759) (.lf 42761029 53362099)) (.spT (.lf 37721656 46984567) (.lf 42823698 53341210))) (.spC (.spT (.lf 37711599 46951250) (.lf 42907420 53320320)) (.spT (.lf 37785327 46917827) (.lf 42991305 53299349)))) (.spC (.spC (.spT (.lf 37859200 46884297) (.lf 43075356 53278295)) (.spT (.lf 37933216 46871797) (.lf 43159570 53278295))) (.spC (.spT (.lf 38007377 46838136) (.lf 43243949 53257160)) (.spT (.lf 38081682 46825587) (.lf 43328492 53257160))))) (.spC (.spC (.spC (.spT (.lf 38174848 46809614) (.lf 43434493 53256921)) (.spT (.lf 38249481 46797009) (.lf 43519409 53256921))) (.spC (.spT (.lf 38324260 46763109) (.lf 43604491 53235651)) (.spT (.lf 38399185 46750455) (.lf 43689740 53235651)))) (.spC (.spC (.spT (.lf 38474002 46737819) (.lf 43774864 53235651)) (.spT (.lf 38568070 46807639) (.lf 43881893 53235651))) (.spC (.spT (.lf 38643472 46795072) (.lf 43967684 53235651)) (.spT (.lf 38737909 46693248) (.lf 44075132 53235651))))))) = true) ∧
    (evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 60973481 79014437) (.lf 70629915 91429851)) (.spT (.lf 61241956 78925215) (.lf 70940908 91395297))) (.spC (.spT (.lf 61481712 78841841) (.lf 71218635 91360742)) (.spT (.lf 61503237 78500974) (.lf 71567404 91360742)))) (.spC (.spC (.spT (.lf 61803543 78437844) (.lf 71916850 91360403)) (.spT (.lf 62136308 78721107) (.lf 72304067 91430806))) (.spC (.spT (.lf 62663050 78671362) (.lf 72587062 91430806)) (.spT (.lf 62746085 78667474) (.lf 73013626 91501900))))) (.spC (.spC (.spC (.spT (.lf 63340238 78925024) (.lf 73371498 91535751)) (.spT (.lf 63506117 78899224) (.lf 73730458 91571647))) (.spC (.spT (.lf 63816635 78908983) (.lf 74090968 91643368)) (.spT (.lf 64191659 78979282) (.lf 74526371 91788502)))) (.spC (.spC (.spT (.lf 64358623 78989780) (.lf 74890034 91861505)) (.spT (.lf 64736833 78987488) (.lf 75330132 91934854))) (.spC (.spT (.lf 65053368 79145667) (.lf 75698465 92008492)) (.spT (.lf 65435660 79218360) (.lf 76143314 92156775)))))) = true) := by sorry

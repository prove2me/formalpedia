-- Prove2me | Theorems.hex_89.hex_52.Thm_SymQStab_Half_Certificate_C4_B9_P00_g05
-- name    : SymQStab.Half.Certificate.C4_B9_P00_g05
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:28:49.161324+00:00
-- url     : https://prove2.me/theorems/89527a06-ce77-54c2-aab8-e6d5c109d633
-- title:
--   Exact Check 4 witness trees for B9 P00, group 6
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B9_P00.lean#L801-L829

import Definitions.hex_f0.hex_c6.Def_YuHalf_Cert_Data_C4_B9_Base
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

theorem SymQStab.Half.Certificate.C4_B9_P00_g05 :
    (evalC4Tree fn4_B9_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 14978057 26902655) (.lf 18795993 33951152)) (.spT (.lf 14758937 26680528) (.lf 18704395 33694677))) (.spC (.spT (.lf 14672514 26484069) (.lf 18594869 33457144)) (.spT (.lf 14601010 26119755) (.lf 18504251 33203413)))) (.spC (.spC (.spT (.lf 14515819 25926991) (.lf 18396286 32969319)) (.spT (.lf 14459227 25739286) (.lf 18324565 32754158))) (.spC (.spT (.lf 14246517 25399480) (.lf 18235542 32522738)) (.spT (.lf 14190975 25213969) (.lf 18164448 32309457))))) (.spC (.spC (.spC (.spT (.lf 14121647 25052626) (.lf 18075708 32113450)) (.spT (.lf 14066592 24868742) (.lf 18005238 31902038))) (.spC (.spT (.lf 13998308 24570680) (.lf 17917834 31709817)) (.spT (.lf 13930023 24413216) (.lf 17830430 31517528)))) (.spC (.spC (.spT (.lf 13598197 24128565) (.lf 17760911 31343935)) (.spT (.lf 13558436 23959243) (.lf 17708978 31153516))) (.spC (.spT (.spC (.lf 13505525 23814884) (.lf 13505525 23814884)) (.lf 17639869 30981081)) (.spT (.spC (.lf 13452923 23671034) (.lf 13452923 23671034)) (.lf 17571165 30809320)))))) = true) := by sorry

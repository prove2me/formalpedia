-- Prove2me | Theorems.hex_75.hex_2e.Thm_SymQStab_Half_Certificate_C4_B6_P03_g05
-- name    : SymQStab.Half.Certificate.C4_B6_P03_g05
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:18:29.217971+00:00
-- url     : https://prove2.me/theorems/752e3f89-f860-503d-87b9-0993849d8086
-- title:
--   Exact Check 4 witness trees for B6 P03, group 6
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B6_P03.lean#L741-L824

import Definitions.hex_81.hex_f8.Def_YuHalf_Cert_Data_C4_B6_Base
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

theorem SymQStab.Half.Certificate.C4_B6_P03_g05 :
    (evalC4Tree fn4_B6_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17185428 19530039) (.lf 20181053 22840993)) (.spT (.lf 17168678 19493926) (.lf 20161384 22801653))) (.lf 31941910 36085020)) (.spT (.spC (.spT (.lf 17151896 19467444) (.lf 20141676 22771938)) (.spT (.lf 17135178 19431402) (.lf 20122044 22732675))) (.lf 31879584 35970492))) (.spC (.spT (.spC (.spT (.lf 17118429 19397994) (.lf 20102375 22696040)) (.spT (.lf 17101744 19362022) (.lf 20082782 22656854))) (.lf 31817380 35868840)) (.spT (.spC (.spT (.lf 17085027 19328704) (.lf 20063151 22620314)) (.spT (.lf 17068375 19292803) (.lf 20043596 22581205))) (.lf 31755298 35767412)))) (.spC (.spC (.spT (.spC (.spT (.lf 17051726 19263630) (.lf 20024045 22548825)) (.spT (.lf 17035107 19227799) (.lf 20004529 22509792))) (.lf 31693403 35641023)) (.spT (.spC (.spT (.lf 17026760 19199472) (.lf 19994728 22479857)) (.spT (.lf 17010165 19163693) (.lf 19975240 22440881))) (.lf 31647000 35543142))) (.spC (.spT (.spC (.spT (.lf 16993537 19130477) (.lf 19955713 22404461)) (.spT (.lf 16976974 19094768) (.lf 19936263 22365561))) (.lf 31585250 35442257)) (.spT (.spC (.spT (.lf 16968644 19069731) (.lf 19926482 22338919)) (.spT (.lf 16952114 19034091) (.lf 19907069 22300095))) (.lf 31523620 35341569))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16935802 19008248) (.lf 19887914 22271109)) (.spT (.lf 16919295 18972660) (.lf 19868530 22232341))) (.lf 31477939 35245225)) (.spT (.spC (.spT (.lf 16902757 18946411) (.lf 19849109 22202906)) (.spT (.lf 16886282 18910893) (.lf 19829763 22164213))) (.lf 31416519 35132360))) (.spC (.spT (.spC (.spT (.lf 16872382 18880596) (.lf 19813439 22131238)) (.spT (.lf 16872382 18841784) (.lf 19813439 22092426))) (.lf 31355278 35032271)) (.spT (.spC (.spT (.lf 16846489 18825135) (.lf 19783033 22070788)) (.spT (.lf 16838255 18788044) (.lf 19773364 22032112))) (.lf 31274778 34901159)))) (.spC (.spC (.spT (.spC (.spT (.lf 16821835 18753931) (.lf 19754082 21994835)) (.spT (.lf 16813618 18736214) (.lf 19744432 21975535))) (.lf 31213753 34788989)) (.spT (.spC (.spT (.lf 16874270 18770449) (.lf 19725173 21929559)) (.spT (.lf 16789012 18675706) (.lf 19715537 21910287))) (.lf 31168075 34655280))) (.spC (.spT (.spC (.spT (.lf 16849559 18716699) (.lf 19696289 21871183)) (.spT (.lf 16756233 18614052) (.lf 19677045 21842317))) (.lf 31122433 34559025)) (.spT (.spC (.spT (.lf 16816670 18657712) (.lf 19657843 21806038)) (.spT (.lf 16816670 18628888) (.lf 19657843 21777214))) (.lf 31076866 34475303)))))) = true) := by sorry

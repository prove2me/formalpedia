-- Prove2me | Theorems.hex_7e.hex_56.Thm_SymQStab_Half_Certificate_C4_B1a_P02_g05
-- name    : SymQStab.Half.Certificate.C4_B1a_P02_g05
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:40:29.702708+00:00
-- url     : https://prove2.me/theorems/7e56369c-69e8-5f93-8abc-9eb946b25830
-- title:
--   Exact Check 4 witness trees for B1a P02, group 6
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B1a_P02.lean#L841-L904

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

theorem SymQStab.Half.Certificate.C4_B1a_P02_g05 :
    (evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12620832 12620832) (.lf 13502593 14316402)) (.spT (.lf 12593960 12593960) (.lf 13476220 14290029))) (.lf 19093849 19093849)) (.spT (.spC (.spT (.lf 12567243 12567243) (.lf 13456489 14261648)) (.spT (.lf 12540679 12540679) (.lf 13430181 14235341))) (.lf 19047435 19047435))) (.spC (.spT (.lf 24283026 24283026) (.lf 26040644 27684530)) (.spT (.lf 24242229 24242229) (.lf 26002555 27633744)))) (.spT (.spC (.spT (.spC (.spT (.lf 12514268 12514268) (.lf 13400511 14205846)) (.spT (.lf 12488008 12488008) (.lf 13380852 14186187))) (.lf 19001615 19001615)) (.spT (.spC (.spT (.lf 12461897 12461897) (.lf 13351548 14152828)) (.spT (.lf 12435935 12435935) (.lf 13332028 14126802))) (.lf 18956379 18956379))) (.spC (.spT (.lf 24202012 24202012) (.lf 25970170 27605148)) (.spT (.lf 24162364 24162364) (.lf 25944783 27554376))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12410119 12410119) (.lf 13305986 14100435)) (.spT (.lf 12384450 12384450) (.lf 13280048 14074497))) (.lf 18911716 18911716)) (.spT (.spC (.spT (.lf 12358925 12358925) (.lf 13260595 14050796)) (.spT (.lf 12333544 12333544) (.lf 13234720 14024921))) (.lf 18867618 18867618))) (.spC (.spT (.lf 24123276 24123276) (.lf 25906852 27527813)) (.spT (.lf 24084738 24084738) (.lf 25868921 27477238)))) (.spT (.spC (.spT (.spC (.spT (.lf 12308305 12308305) (.lf 13208915 13996267)) (.spT (.lf 12283207 12283207) (.lf 13189566 13976918))) (.lf 18824073 18824073)) (.spT (.spC (.spT (.lf 12258249 12258249) (.lf 13163784 13943839)) (.spT (.lf 12233430 12233430) (.lf 13138048 13918103))) (.lf 18781073 18781073))) (.spC (.spT (.lf 24046741 24046741) (.lf 25843633 27443295)) (.spT (.lf 24009274 24009274) (.lf 25805850 27405512)))))) = true) := by sorry

-- Prove2me | Theorems.hex_ad.hex_4f.Thm_SymQStab_Half_Certificate_C4_B8_P01_g05
-- name    : SymQStab.Half.Certificate.C4_B8_P01_g05
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:34:42.113238+00:00
-- url     : https://prove2.me/theorems/ad4f83b3-fa00-5cdf-b40e-f1d93538cb73
-- title:
--   Exact Check 4 witness trees for B8 P01, group 6
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B8_P01.lean#L771-L859

import Definitions.hex_f8.hex_aa.Def_YuHalf_Cert_Data_C4_B8_Base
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

theorem SymQStab.Half.Certificate.C4_B8_P01_g05 :
    (evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 40620296 63090808) (.lf 40620296 63090808)) (.spC (.lf 39522450 61326413) (.lf 39522450 61326413))) (.spC (.spC (.lf 38305790 59842420) (.lf 38305790 59842420)) (.spC (.lf 37274480 58626947) (.lf 37274480 58626947)))) (.spC (.spC (.spC (.lf 36547706 57296712) (.lf 36547706 57296712)) (.spC (.lf 36051904 56092621) (.lf 36051904 56092621))) (.spC (.spC (.lf 35703229 55115237) (.lf 35703229 55115237)) (.spC (.lf 35355921 54142776) (.lf 35286867 53935612))))) (.spC (.spC (.spC (.spC (.lf 35042756 53283495) (.lf 34974313 53078166)) (.spC (.lf 34770050 52499465) (.spC (.lf 34736095 52329689) (.lf 34736095 52329689)))) (.spC (.spC (.spC (.lf 34601656 51959930) (.lf 34601656 51959930)) (.spC (.lf 34500383 51656111) (.lf 34500383 51656111))) (.spC (.spC (.lf 34432868 51285237) (.lf 34432868 51285237)) (.spC (.lf 34298626 51016754) (.lf 34298626 51016754))))) (.spC (.spC (.spC (.spC (.lf 34216648 50688336) (.lf 34216648 50638214)) (.spC (.lf 34149883 50421279) (.spT (.lf 29733225 43887937) (.lf 34133209 50354580)))) (.spC (.spC (.spT (.lf 29704202 43760981) (.lf 34099892 50221312)) (.spT (.lf 29675209 43634149) (.lf 34066607 50088174))) (.spC (.spT (.lf 29646243 43507441) (.lf 34033355 49955166)) (.spT (.lf 29617306 43380856) (.lf 34000136 49822288))))) (.spC (.spC (.spC (.spT (.lf 29588396 43271163) (.lf 33966947 49706308)) (.spT (.lf 29559515 43144826) (.lf 33933793 49573689))) (.spC (.spT (.lf 29530662 43035157) (.lf 33900670 49457745)) (.spT (.lf 29516250 42922476) (.lf 33884126 49341930)))) (.spC (.spC (.spT (.lf 29487489 42813207) (.lf 33851108 49226405)) (.spT (.lf 29473098 42766774) (.lf 33834587 49110760))) (.spC (.spT (.lf 29429945 42660466) (.lf 33785049 48995162)) (.spT (.lf 29363959 42495500) (.lf 33785049 48896183)))))))) = true) ∧
    (evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 60001334 93603876) (.lf 69503808 108536334)) (.spT (.lf 59476541 92248490) (.lf 68895903 107050344))) (.spC (.spT (.lf 58779524 91279672) (.lf 68088499 105642090)) (.spT (.lf 57737290 89724053) (.lf 67032863 104256568)))) (.spC (.spC (.spT (.lf 57093614 89225135) (.lf 66135589 103175610)) (.spT (.lf 56171825 87849991) (.lf 65363578 102403600))) (.spC (.spT (.lf 55630010 87487697) (.lf 64733102 101900927)) (.spT (.lf 54767529 86268463) (.lf 63729488 100458232))))) (.spC (.spC (.spC (.spT (.lf 54351872 85561365) (.lf 63245815 99643441)) (.spT (.lf 54087257 84767761) (.lf 62937900 98781278))) (.spC (.spT (.lf 53823569 83976613) (.lf 62631063 97921811)) (.spT (.lf 53613731 83237410) (.lf 62386887 97128240)))) (.spC (.spC (.spT (.lf 53406731 82748176) (.lf 62146014 96342617)) (.spT (.lf 53198517 82074322) (.lf 61903729 95615763))) (.spC (.spT (.lf 53042712 81449527) (.lf 61722429 94951308)) (.spT (.lf 52835918 80840424) (.lf 61481795 94289567)))))) (.spC (.spC (.spC (.spC (.spT (.lf 52713139 80244234) (.lf 61338926 93662124)) (.spT (.lf 52558857 79864138) (.lf 61159397 93003852))) (.spC (.spT (.lf 52218313 79175450) (.lf 61040585 92528078)) (.spT (.lf 52065479 78678565) (.lf 60861929 91992112)))) (.spC (.spC (.spT (.lf 51989482 78371966) (.lf 60773094 91428685)) (.spT (.lf 51888040 77923116) (.lf 60654512 90954359))) (.spC (.spT (.lf 51575459 77261471) (.lf 60565677 90510212)) (.spT (.lf 51499983 76837696) (.lf 60477044 90067049))))) (.spC (.spC (.spC (.spT (.lf 51897079 76889116) (.lf 60389329 89627490)) (.spT (.lf 51375117 76047255) (.lf 60330412 89244533))) (.spC (.spT (.lf 51324848 75676867) (.lf 60271381 88861231)) (.spT (.lf 51745185 75777932) (.lf 60212579 88479022)))) (.spC (.spC (.spT (.lf 51694752 75466729) (.lf 60153893 88155440)) (.spT (.lf 51644268 75126656) (.lf 60095149 87802976))) (.spC (.spT (.lf 51174824 74833382) (.lf 60095206 87509715)) (.spT (.lf 51124848 74493641) (.lf 60036519 87157594))))))) = true) := by sorry

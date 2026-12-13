-- Prove2me | Theorems.hex_b3.hex_40.Thm_SymQStab_Half_Certificate_C4_B3_P00_g05
-- name    : SymQStab.Half.Certificate.C4_B3_P00_g05
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:27:18.294136+00:00
-- url     : https://prove2.me/theorems/b3400428-f412-5b1e-b251-9cdb933cab73
-- title:
--   Exact Check 4 witness trees for B3 P00, group 6
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B3_P00.lean#L846-L889

import Definitions.hex_4b.hex_86.Def_YuHalf_Cert_Data_C4_B3_Base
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

theorem SymQStab.Half.Certificate.C4_B3_P00_g05 :
    (evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 59178108 59178108) (.lf 58578617 77319305)) (.spT (.lf 58871791 58871791) (.lf 58350240 76919645))) (.spC (.spT (.lf 58589242 58589242) (.lf 58179347 76577914)) (.spT (.lf 58328312 58328312) (.lf 58009232 76237684)))) (.spC (.spC (.spT (.lf 58087098 58087098) (.lf 57867795 75954809)) (.spT (.lf 57863912 57863912) (.lf 57726586 75672390))) (.spC (.spT (.lf 57657246 57657246) (.lf 57586282 75419695)) (.spT (.lf 57465753 57465753) (.lf 57473919 75194968))))) (.spC (.spC (.spC (.spT (.lf 57288226 57288226) (.lf 57362472 74970784)) (.spT (.lf 57123579 57123579) (.lf 57278486 74746821))) (.spC (.spT (.lf 56970831 56970831) (.lf 57166832 74579313)) (.spT (.lf 56829099 56829099) (.lf 57111005 74383918)))) (.spC (.spC (.spT (.lf 56697579 56697579) (.lf 57027564 74217198)) (.spT (.lf 56575544 56575544) (.lf 56999732 74078039))) (.spC (.spT (.lf 56462331 56462331) (.lf 56916290 73939042)) (.spT (.lf 56357336 56357336) (.lf 56888513 73800154)))))) (.spC (.spC (.spC (.spC (.spT (.lf 56260005 56260005) (.lf 56810630 73670447)) (.spT (.lf 56169834 56169834) (.lf 56782891 73559489))) (.spC (.spT (.lf 56086359 56086359) (.lf 56755178 73448598)) (.spT (.lf 56009154 56009154) (.lf 56755178 73365461)))) (.spC (.spC (.spT (.lf 55937826 55937826) (.lf 56727344 73282039)) (.spT (.lf 55872015 55872015) (.lf 56699645 73171243))) (.spC (.spT (.lf 55811386 55811386) (.lf 56699672 73115954)) (.spT (.lf 55755633 55755633) (.lf 56672000 73032938))))) (.spC (.spC (.spC (.spT (.lf 55704468 55704468) (.lf 56672216 72977972)) (.spT (.lf 55657628 55657628) (.lf 56672216 72894956))) (.spC (.spT (.lf 55614868 55614868) (.lf 56672216 72839612)) (.spT (.lf 55575958 55575958) (.lf 56672216 72784268)))) (.spC (.spC (.spT (.lf 55540686 55540686) (.lf 56672203 72756610)) (.spT (.lf 55508855 55508855) (.lf 56672203 72701266))) (.spC (.spT (.lf 55480281 55480281) (.lf 56699888 72673567)) (.spT (.lf 55454790 55454790) (.lf 56699888 72618196))))))) = true) := by sorry

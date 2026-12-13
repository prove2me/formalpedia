-- Prove2me | Theorems.hex_b3.hex_b4.Thm_SymQStab_Half_Certificate_C4_B7_P01_g05
-- name    : SymQStab.Half.Certificate.C4_B7_P01_g05
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:17:04.685416+00:00
-- url     : https://prove2.me/theorems/b3b4d854-024f-5422-b906-1c749b2ff1b8
-- title:
--   Exact Check 4 witness trees for B7 P01, group 6
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B7_P01.lean#L786-L869

import Definitions.hex_ce.hex_48.Def_YuHalf_Cert_Data_C4_B7_Base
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

theorem SymQStab.Half.Certificate.C4_B7_P01_g05 :
    (evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10368888 14792476) (.lf 12580263 17937541)) (.spT (.lf 10348666 14749540) (.lf 12555728 17888472))) (.lf 21401690 30632333)) (.spT (.spC (.spT (.lf 10333529 14704816) (.lf 12537362 17839157)) (.spT (.lf 10313366 14668121) (.lf 12512899 17796346))) (.lf 21405382 30447902))) (.spC (.spT (.spC (.spT (.lf 10244440 14581286) (.lf 12488460 17752184)) (.spT (.lf 10229433 14543246) (.lf 12470166 17709499))) (.lf 21342712 30330112)) (.spT (.spC (.spT (.lf 10210081 14504972) (.lf 12446575 17665235)) (.spT (.lf 10195183 14467207) (.lf 12428414 17622859))) (.lf 21301068 30284793)))) (.spC (.spC (.spT (.spC (.spT (.lf 10174993 14428903) (.lf 12403800 17578305)) (.spT (.lf 10160139 14391249) (.lf 12385693 17536054))) (.lf 21303946 30166650)) (.spT (.spC (.spT (.lf 10140275 14359484) (.lf 12361478 17498141)) (.spT (.lf 10120528 14317451) (.lf 12337405 17449995))) (.lf 21241593 30049642))) (.spC (.spT (.spC (.spT (.lf 10105765 14282593) (.lf 12319409 17410568)) (.spT (.lf 10090984 14245123) (.lf 12301390 17368522))) (.lf 21200267 29955670)) (.spT (.spC (.spT (.lf 10071311 14206741) (.lf 12277407 17324052)) (.spT (.lf 10032621 14145418) (.lf 12259432 17282108))) (.lf 21148610 29850569))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9994632 14087995) (.lf 12242229 17244194)) (.spT (.lf 9975112 14058293) (.lf 12218318 17208328))) (.lf 21098310 29746896)) (.spT (.spC (.spT (.lf 9955648 14019253) (.lf 12194478 17163142)) (.spT (.lf 9945907 13986533) (.lf 12182546 17127346))) (.lf 21057142 29653380))) (.spC (.spT (.spC (.spT (.lf 9926500 13955316) (.lf 12158775 17090000)) (.spT (.lf 9911931 13918277) (.lf 12140929 17048361))) (.lf 20995491 29537721)) (.spT (.spC (.spT (.lf 9897437 13889785) (.lf 12123177 17015291)) (.spT (.lf 9882896 13852818) (.lf 12105366 16973733))) (.lf 20954525 29444661)))) (.spC (.spC (.spT (.spC (.spT (.lf 9868327 13818228) (.lf 12087521 16934542)) (.spT (.lf 9848978 13776936) (.lf 12063819 16887140))) (.lf 20913377 29351355)) (.spT (.spC (.spT (.lf 9839397 13758829) (.lf 12052085 16866007)) (.spT (.lf 9829741 13726396) (.lf 12040257 16830525))) (.lf 20872531 29258568))) (.spC (.spT (.spC (.spT (.lf 9811158 13688040) (.lf 12017495 16786300)) (.spT (.lf 9778175 13632565) (.lf 12005816 16751264))) (.lf 20960575 29294933)) (.spT (.spC (.spT (.lf 9735692 13582105) (.lf 11982390 16718121)) (.spT (.lf 9716751 13553238) (.lf 11959078 16683153))) (.lf 20919676 29202347)))))) = true) := by sorry

-- Prove2me | Theorems.hex_73.hex_d0.Thm_SymQStab_Half_Certificate_C4_B1a_P06_g05
-- name    : SymQStab.Half.Certificate.C4_B1a_P06_g05
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:28:05.041867+00:00
-- url     : https://prove2.me/theorems/73d06eda-7250-50c3-8603-953e9d6f1f45
-- title:
--   Exact Check 4 witness trees for B1a P06, group 6
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B1a_P06.lean#L886-L969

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

theorem SymQStab.Half.Certificate.C4_B1a_P06_g05 :
    (evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 59368813 59368813) (.lf 62348479 66213602)) (.spT (.lf 59282138 59282138) (.lf 62226586 66091709))) (.lf 84429434 84429434)) (.spT (.spC (.lf 62007136 65936550) (.spT (.lf 59115487 59115487) (.lf 62097966 65906273))) (.lf 84250782 84250782))) (.spC (.spT (.spC (.spT (.lf 59035416 59035416) (.lf 62044726 65812159)) (.spT (.lf 58957452 58957452) (.lf 61953707 65690801))) (.lf 84083230 84083230)) (.spT (.spC (.spT (.lf 58881552 58881552) (.lf 61885880 65652036)) (.spT (.lf 58807673 58807673) (.lf 61855722 65561559))) (.lf 83926314 83926314)))) (.spC (.spC (.spT (.spC (.spT (.lf 58735772 58735772) (.lf 61765361 65467738)) (.spT (.lf 58665809 58665809) (.lf 61705161 65377438))) (.lf 83779595 83779595)) (.spT (.spC (.spT (.lf 58597745 58597745) (.lf 61644917 65313409)) (.spT (.lf 58531542 58531542) (.lf 61584805 65223241))) (.lf 83642660 83642660))) (.spC (.spT (.spC (.spT (.lf 58467161 58467161) (.lf 61554573 65154450)) (.spT (.lf 58404568 58404568) (.lf 61494549 65094426))) (.lf 83515122 83515122)) (.spT (.spC (.spT (.lf 58343726 58343726) (.lf 61434525 65030584)) (.spT (.lf 58284602 58284602) (.lf 61404557 64940680))) (.lf 83396612 83396612))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 58227163 58227163) (.lf 61344775 64876472)) (.spT (.lf 58171376 58171376) (.lf 61284897 64816594))) (.lf 83286784 83286784)) (.spT (.spC (.spT (.lf 58117209 58117209) (.lf 61255002 64752996)) (.spT (.lf 58064633 58064633) (.lf 61195212 64693206))) (.lf 83185310 83185310))) (.spC (.spT (.spC (.spT (.lf 58013617 58013617) (.lf 61165346 64629636)) (.spT (.lf 57964133 57964133) (.lf 61135495 64569933))) (.lf 83091879 83091879)) (.spT (.spC (.spT (.lf 57916152 57916152) (.lf 61105643 64530926)) (.spT (.lf 57869647 57869647) (.lf 61045970 64471252))) (.lf 83006198 83006198)))) (.spC (.spC (.spT (.spC (.spT (.lf 57824591 57824591) (.lf 61016438 64413024)) (.spT (.lf 57780958 57780958) (.lf 60956852 64383231))) (.lf 82927988 82927988)) (.spT (.spC (.spT (.lf 57738723 57738723) (.lf 60947838 64340274)) (.spT (.lf 57697861 57697861) (.lf 60918194 64280986))) (.lf 82856986 82856986))) (.spC (.spT (.spC (.spT (.lf 57658348 57658348) (.lf 60918108 64241852)) (.spT (.lf 57620160 57620160) (.lf 60858849 64182593))) (.lf 82792942 82792942)) (.spT (.spC (.spT (.lf 57583276 57583276) (.lf 60799445 64123786)) (.spT (.lf 57547671 57547671) (.lf 60799445 64064585))) (.lf 82735618 82735618)))))) = true) := by sorry

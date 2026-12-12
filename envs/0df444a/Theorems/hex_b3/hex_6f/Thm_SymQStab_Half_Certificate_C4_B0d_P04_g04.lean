-- Prove2me | Theorems.hex_b3.hex_6f.Thm_SymQStab_Half_Certificate_C4_B0d_P04_g04
-- name    : SymQStab.Half.Certificate.C4_B0d_P04_g04
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T22:37:17.298038+00:00
-- url     : https://prove2.me/theorems/b36f6ce1-29d8-568b-b91a-e3f261c2526f
-- title:
--   Exact Check 4 witness trees for B0d P04, group 5
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B0d_P04.lean#L856-L919

import Definitions.hex_eb.hex_5b.Def_YuHalf_Cert_Data_C4_B0d_Base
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

theorem SymQStab.Half.Certificate.C4_B0d_P04_g04 :
    (evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12349448 12349448) (.lf 13352264 13934717)) (.spT (.lf 12325272 12325272) (.lf 13326223 13902167))) (.lf 18838106 18838106)) (.spT (.spC (.spT (.lf 12301229 12301229) (.lf 13300202 13876489)) (.spT (.lf 12277317 12277317) (.lf 13280729 13863507))) (.lf 18783778 18783778))) (.spC (.spT (.lf 24038715 24038715) (.lf 26035019 27190804)) (.spT (.lf 23979396 23979396) (.lf 25971550 27127335)))) (.spT (.spC (.spT (.spC (.spT (.lf 12253536 12253536) (.lf 13248321 13826183)) (.spT (.lf 12229885 12229885) (.lf 13228905 13806767))) (.lf 18730091 18730091)) (.spT (.spC (.spT (.lf 12206362 12206362) (.lf 13203061 13781322)) (.spT (.lf 12182966 12182966) (.lf 13183711 13761972))) (.lf 18677032 18677032))) (.spC (.spT (.lf 23920808 23920808) (.lf 25933332 27100496)) (.spT (.lf 23862939 23862939) (.lf 25857577 27012116))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12159697 12159697) (.lf 13164608 13743145)) (.spT (.lf 12136553 12136553) (.lf 13138896 13717433))) (.lf 18624592 18624592)) (.spT (.spC (.spT (.lf 12113533 12113533) (.lf 13113184 13685633)) (.spT (.lf 12090637 12090637) (.lf 13087547 13653587))) (.lf 18572762 18572762))) (.spC (.spT (.lf 23805779 23805779) (.lf 25800178 26953331)) (.spT (.lf 23749316 23749316) (.lf 25737190 26890343)))) (.spT (.spC (.spT (.spC (.spT (.lf 12067863 12067863) (.lf 13064719 13636139)) (.spT (.lf 12045210 12045210) (.lf 13045553 13623362))) (.lf 18521531 18521531)) (.spT (.spC (.spT (.lf 12022678 12022678) (.lf 13023029 13588417)) (.spT (.lf 12000266 12000266) (.lf 12997668 13569396))) (.lf 18470889 18470889))) (.spC (.spT (.lf 23693538 23693538) (.lf 25674446 26828925)) (.spT (.lf 23638435 23638435) (.lf 25624301 26778779)))))) = true) := by sorry

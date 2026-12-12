-- Prove2me | Theorems.hex_af.hex_45.Thm_SymQStab_Half_Certificate_C4_B10_P00_g04
-- name    : SymQStab.Half.Certificate.C4_B10_P00_g04
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T22:43:28.633765+00:00
-- url     : https://prove2.me/theorems/af459c67-710c-5428-bdb2-6d10c38473ec
-- title:
--   Exact Check 4 witness trees for B10 P00, group 5
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B10_P00.lean#L801-L879

import Definitions.hex_9e.hex_51.Def_YuHalf_Cert_Data_C4_B10_Base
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

theorem SymQStab.Half.Certificate.C4_B10_P00_g04 :
    (evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 12916913 23495489) (.lf 12916913 23495489)) (.lf 16871070 30744777)) (.spT (.spC (.lf 12866604 23343021) (.lf 12866604 23343021)) (.lf 16805360 30564074))) (.spC (.spT (.spC (.lf 12828872 23200178) (.spT (.lf 10782078 19574831) (.lf 12778759 23168857))) (.lf 16756077 30400055)) (.spT (.spC (.spT (.lf 10750572 19476707) (.lf 12741419 23085116)) (.spT (.lf 10718984 19399954) (.lf 12703980 22997761))) (.lf 16690751 30269403)))) (.spC (.spC (.spT (.spC (.spT (.lf 10703423 19307380) (.lf 12685539 22924741)) (.spT (.lf 10672248 19244020) (.lf 12648591 22850844))) (.lf 16642167 30107160)) (.spT (.spC (.spT (.lf 10641012 19174852) (.lf 12611570 22771120)) (.spT (.lf 10565965 19054642) (.lf 12580870 22691300))) (.lf 16593459 29944798))) (.spC (.spT (.spC (.spT (.lf 10540272 18986131) (.lf 12550278 22613946)) (.spT (.lf 10470777 18919745) (.lf 12525789 22540481))) (.lf 16545034 29815666)) (.spT (.spC (.spT (.lf 10440131 18855195) (.lf 12489129 22465334)) (.spT (.lf 10419720 18789003) (.lf 12464712 22392084))) (.lf 16496610 29670392))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10386556 18726976) (.lf 12425039 22318589)) (.spT (.lf 10366309 18661316) (.lf 12400819 22245928))) (.lf 16448754 29542841)) (.spT (.spC (.spT (.lf 10346063 18502890) (.lf 12376598 22177193)) (.spT (.lf 10325875 18443649) (.lf 12352449 22110782))) (.lf 16400611 29398413))) (.spC (.spT (.spC (.spT (.lf 10297428 18382192) (.lf 12318418 22039222)) (.spT (.lf 10176370 18325152) (.lf 12288446 21973284))) (.lf 16368610 29286408)) (.spT (.spC (.spT (.lf 10156513 18263861) (.lf 12264469 21904875)) (.spT (.lf 10131765 18201011) (.lf 12234585 21833153))) (.lf 16320749 29142824)))) (.spC (.spC (.spT (.spC (.spT (.lf 10116877 18146011) (.lf 12216606 21772816)) (.spT (.lf 10087267 18085114) (.lf 12180851 21701304))) (.lf 16272917 29031268)) (.spT (.spC (.spT (.lf 10162562 18027046) (.lf 12157083 21636180)) (.spT (.lf 10047883 17879841) (.lf 12133292 21576703))) (.lf 16241165 28904260))) (.spC (.spT (.spC (.spT (.lf 10024958 17867965) (.lf 12105610 21509105)) (.spT (.lf 10005416 17810169) (.lf 12082012 21444212))) (.lf 16193692 28777716)) (.spT (.spC (.spT (.lf 9991816 17714298) (.lf 12065589 21390532)) (.spT (.lf 9962714 17654721) (.lf 12030447 21320247))) (.lf 16162094 28667125)))))) = true) := by sorry

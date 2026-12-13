-- Prove2me | Theorems.hex_54.hex_07.Thm_SymQStab_Half_Certificate_C4_B13_P01_g05
-- name    : SymQStab.Half.Certificate.C4_B13_P01_g05
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:46:18.154157+00:00
-- url     : https://prove2.me/theorems/5407f75d-80e1-59c7-a24b-f276e3db983f
-- title:
--   Exact Check 4 witness trees for B13 P01, group 6
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B13_P01.lean#L816-L899

import Definitions.hex_fe.hex_77.Def_YuHalf_Cert_Data_C4_B13_Base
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

theorem SymQStab.Half.Certificate.C4_B13_P01_g05 :
    (evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12138350 18179759) (.lf 14254209 21297867)) (.spT (.lf 12126507 18148034) (.lf 14240302 21263100))) (.lf 18411704 27496955)) (.spT (.spC (.spT (.lf 12114674 18109176) (.lf 14226406 21221202)) (.spT (.lf 12096936 18072073) (.lf 14205576 21179543))) (.lf 18384760 27425104))) (.spC (.spT (.spC (.spT (.lf 12085131 18037200) (.lf 14191714 21141638)) (.spT (.lf 12073318 17998617) (.lf 14177841 21100020))) (.lf 18366819 27353359)) (.spT (.spC (.spT (.lf 12067446 17970199) (.lf 14170946 21070093)) (.spT (.lf 12055650 17931672) (.lf 14157093 21028536))) (.lf 18339941 27272724)))) (.spC (.spC (.spT (.spC (.spT (.lf 12037967 17906252) (.lf 14136328 20998573)) (.spT (.lf 12037967 17864756) (.lf 14136328 20957077))) (.lf 18313040 27192107)) (.spT (.spC (.spT (.lf 12014450 17833019) (.lf 14108711 20919300)) (.spT (.lf 12014450 17805382) (.lf 14108711 20891663))) (.lf 18295165 27120606))) (.spC (.spT (.spC (.spT (.lf 11996847 17772214) (.lf 14088041 20853973)) (.spT (.lf 11990969 17691110) (.lf 14081138 20826363))) (.lf 18277312 27049228)) (.spT (.spC (.spT (.lf 11973422 17707056) (.lf 14060532 20782797)) (.spT (.lf 11918498 17624562) (.lf 14060532 20755228))) (.lf 18250565 26968986))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11929651 17585805) (.lf 14041336 20712196)) (.spT (.lf 11945467 17561576) (.lf 14027704 20684932))) (.lf 18232872 26897952)) (.spT (.spC (.spT (.lf 11922209 17529772) (.lf 14000393 20647047)) (.spT (.lf 11867520 17488915) (.lf 14000393 20606190))) (.lf 18215075 26826764))) (.spC (.spT (.spC (.spT (.lf 11855937 17463021) (.lf 13986727 20577254)) (.spT (.lf 11844404 17425233) (.lf 13973121 20536436))) (.lf 18197295 26764545)) (.spT (.spC (.spT (.lf 11838603 17402565) (.lf 13966279 20512244)) (.spT (.lf 11827082 17371610) (.lf 13952686 20478263))) (.lf 18179533 26693496)))) (.spC (.spC (.spT (.spC (.spT (.lf 11821293 17342166) (.lf 13945857 20447298)) (.spT (.lf 11804027 17305964) (.lf 13925488 20406561))) (.lf 18161788 26622517)) (.spT (.spC (.spT (.lf 11798255 17278633) (.lf 13918678 20377714)) (.spT (.lf 11786755 17240956) (.lf 13905112 20337016))) (.lf 18144061 26560471))) (.spC (.spT (.spC (.spT (.lf 11775245 17216113) (.lf 13891533 20309150)) (.spT (.lf 11769504 17183756) (.lf 13884760 20275284))) (.lf 18117504 26489630)) (.spT (.spC (.spT (.lf 11752280 17156468) (.lf 13864441 20243473)) (.spT (.lf 11746542 17130896) (.lf 13857671 20216394))) (.lf 18108658 26427705)))))) = true) := by sorry

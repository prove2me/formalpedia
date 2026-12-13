-- Prove2me | Theorems.hex_b0.hex_6d.Thm_SymQStab_Half_Certificate_C4_B3_P03_g05
-- name    : SymQStab.Half.Certificate.C4_B3_P03_g05
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:39:03.967506+00:00
-- url     : https://prove2.me/theorems/b06d1fad-e2ca-5ab9-886e-387d49b471e9
-- title:
--   Exact Check 4 witness trees for B3 P03, group 6
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B3_P03.lean#L856-L899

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

theorem SymQStab.Half.Certificate.C4_B3_P03_g05 :
    (evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 41337716 41337716) (.lf 42417858 49438697)) (.spT (.lf 41251146 41251146) (.lf 42355753 49314486))) (.spC (.spT (.lf 41166423 41166423) (.lf 42273107 49231841)) (.spT (.lf 41083508 41083508) (.lf 42211244 49108115)))) (.spC (.spC (.spT (.lf 41002361 41002361) (.lf 42149501 49025710)) (.spT (.lf 40922945 40922945) (.lf 42108380 48922907))) (.spC (.spT (.lf 40845223 40845223) (.lf 42046738 48820183)) (.spT (.lf 40769160 40769160) (.lf 41985176 48738101))))) (.spC (.spC (.spC (.spT (.lf 40694721 40694721) (.lf 41923990 48615451)) (.spT (.lf 40621873 40621873) (.lf 41883069 48533608))) (.spC (.spT (.lf 40550584 40550584) (.lf 41821846 48431584)) (.spT (.lf 40480821 40480821) (.lf 41781004 48370321)))) (.spC (.spC (.spT (.lf 40412554 40412554) (.lf 41719841 48268436)) (.spT (.lf 40345753 40345753) (.lf 41679119 48186992))) (.spC (.spT (.lf 40280389 40280389) (.lf 41638437 48105587)) (.spT (.lf 40216434 40216434) (.lf 41577473 48024302)))))) (.spC (.spC (.spC (.spC (.spT (.lf 40153860 40153860) (.lf 41536338 47921756)) (.spT (.lf 40092641 40092641) (.lf 41495815 47860971))) (.spC (.spT (.lf 40032751 40032751) (.lf 41455321 47780004)) (.spT (.lf 39974164 39974164) (.lf 41414857 47699076)))) (.spC (.spC (.spT (.lf 39916856 39916856) (.lf 41374452 47638508)) (.spT (.lf 39860803 39860803) (.lf 41334067 47557738))) (.spC (.spT (.lf 39805981 39805981) (.lf 41293722 47497200)) (.spT (.lf 39752368 39752368) (.lf 41253415 47416587))))) (.spC (.spC (.spC (.spT (.lf 39699942 39699942) (.lf 41233537 47356716)) (.spT (.lf 39648682 39648682) (.lf 41193289 47296345))) (.spC (.spT (.lf 39598565 39598565) (.lf 41153081 47215929)) (.spT (.lf 39549572 39549572) (.lf 41112912 47155675)))) (.spC (.spC (.spT (.lf 39501683 39501683) (.lf 41092798 47095314)) (.spT (.lf 39454879 39454879) (.lf 41052688 47035149))) (.spC (.spT (.lf 39409140 39409140) (.lf 41032633 46975013)) (.spT (.lf 39364448 39364448) (.lf 41012607 46914936))))))) = true) := by sorry

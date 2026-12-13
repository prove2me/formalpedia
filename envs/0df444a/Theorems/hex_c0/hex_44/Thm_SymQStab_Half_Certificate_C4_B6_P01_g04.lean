-- Prove2me | Theorems.hex_c0.hex_44.Thm_SymQStab_Half_Certificate_C4_B6_P01_g04
-- name    : SymQStab.Half.Certificate.C4_B6_P01_g04
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:19:12.078959+00:00
-- url     : https://prove2.me/theorems/c0445c7b-e9a3-5d67-b554-335a568c134a
-- title:
--   Exact Check 4 witness trees for B6 P01, group 5
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B6_P01.lean#L726-L819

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

theorem SymQStab.Half.Certificate.C4_B6_P01_g04 :
    (evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1375485734 2324889866) (.lf 1375485734 2324889866)) (.spC (.lf 1813140286 3237712217) (.lf 1813140286 3237712217))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 16)) (B.ofRat 1 16)))) = true) ∧
    (evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15773781 21924200) (.lf 18354946 25509150)) (.spT (.lf 15656481 21792046) (.lf 18301640 25438076))) (.lf 23524885 32700760)) (.spT (.spT (.lf 15623266 21764218) (.lf 18097539 25228200)) (.lf 23398839 32540337))) (.spT (.spC (.spT (.lf 15486345 21577708) (.lf 18102759 25184117)) (.spT (.lf 15450608 21574736) (.lf 17978889 25016008))) (.lf 23194183 32313030))) (.spC (.spT (.spC (.spT (.lf 15309035 21358952) (.lf 17895493 24924069)) (.spT (.lf 15227485 21265283) (.lf 17800165 24811410))) (.lf 22947127 31965055)) (.spT (.spC (.spT (.lf 15152568 21184402) (.lf 17712591 24713082)) (.spT (.lf 15057038 21060618) (.lf 17600921 24567052))) (.lf 22745640 31752375)))) (.spC (.spC (.spT (.spC (.spT (.lf 14916310 20805906) (.lf 17516400 24500771)) (.spT (.lf 14897443 20878448) (.lf 17414363 24347715))) (.lf 22515540 31468853)) (.spT (.spC (.spT (.lf 14810830 20705857) (.lf 17313117 24222584)) (.spT (.lf 14714462 20645215) (.lf 17279368 24222584))) (.lf 22341001 31294314))) (.spC (.spT (.spC (.spT (.lf 14584153 20446082) (.lf 17126345 23991771)) (.spT (.lf 14522339 20352840) (.lf 17092960 23991771))) (.lf 22099989 30987212)) (.spT (.spC (.spT (.lf 14503684 20332007) (.lf 16877014 23628298)) (.spT (.lf 14371832 20208396) (.lf 16877014 23702465))) (.lf 21820786 30579146))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14299796 20124455) (.lf 16792421 23601011)) (.spT (.lf 14195061 19961332) (.lf 16669430 23412425))) (.lf 21711413 30547249)) (.spT (.spC (.spT (.lf 14160963 19957320) (.lf 16629388 23400123)) (.spT (.lf 14105647 19849225) (.lf 16564429 23343284))) (.lf 21500623 30262682))) (.spC (.spT (.spC (.spT (.lf 13972567 19699337) (.lf 16483766 23240771)) (.spT (.lf 13941001 19682422) (.lf 16371084 23071748))) (.lf 21312344 30043235)) (.spT (.spC (.spT (.lf 13849881 19569421) (.lf 16339030 23079760)) (.spT (.lf 13741679 19405373) (.lf 16211382 22888287))) (.lf 21125211 29814517)))) (.spC (.spC (.spT (.spC (.spT (.lf 13695378 19363509) (.lf 16156760 22834688)) (.spT (.lf 13651836 19327794) (.lf 16031513 22646818))) (.lf 20939120 29587119)) (.spT (.spC (.spT (.lf 13549128 19179301) (.lf 15984225 22613412)) (.spT (.lf 13496408 19130468) (.lf 15922030 22551217))) (.lf 20796121 29444120))) (.spC (.spT (.spC (.spT (.lf 13443839 19018483) (.lf 15860012 22487860)) (.spT (.lf 13329612 18885138) (.lf 15798059 22402675))) (.lf 20715118 29423613)) (.spT (.spC (.spT (.lf 13313467 18917012) (.lf 15706210 22291393)) (.spT (.lf 13235611 18814280) (.lf 15614361 22168928))) (.lf 20474245 29062303)))))) = true) := by sorry

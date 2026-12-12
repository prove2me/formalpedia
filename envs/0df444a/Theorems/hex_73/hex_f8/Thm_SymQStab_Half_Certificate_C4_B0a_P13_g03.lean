-- Prove2me | Theorems.hex_73.hex_f8.Thm_SymQStab_Half_Certificate_C4_B0a_P13_g03
-- name    : SymQStab.Half.Certificate.C4_B0a_P13_g03
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T22:14:19.637209+00:00
-- url     : https://prove2.me/theorems/73f8d37f-e74b-538f-ad01-b95b9459e3e7
-- title:
--   Exact Check 4 witness trees for B0a P13, group 4
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B0a_P13.lean#L866-L994

import Definitions.hex_be.hex_ca.Def_YuHalf_Cert_Data_C4_B0a_Base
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

theorem SymQStab.Half.Certificate.C4_B0a_P13_g03 :
    (evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15256263 15256263) (.lf 16570890 16611096)) (.spT (.lf 15250032 15250032) (.lf 16562803 16603008))) (.lf 21922696 21922696)) (.spT (.spC (.spT (.lf 15243832 15243832) (.lf 16554708 16593629)) (.spT (.lf 15237662 15237662) (.lf 16546628 16585550))) (.lf 21904873 21904873))) (.spC (.spT (.lf 27258337 27258337) (.lf 29875066 29966114)) (.spT (.lf 27236176 27236176) (.lf 29860479 29951527)))) (.spT (.spC (.spT (.spC (.spT (.lf 15231522 15231522) (.lf 16538572 16578808)) (.spT (.lf 15225412 15225412) (.lf 16538572 16578808))) (.lf 21887224 21887224)) (.spT (.spC (.spT (.lf 15219333 15219333) (.lf 16530497 16573340)) (.spT (.lf 15213283 15213283) (.lf 16522429 16565273))) (.lf 21869747 21869747))) (.spC (.spT (.lf 27214232 27214232) (.lf 29831361 29915573)) (.spT (.lf 27192502 27192502) (.lf 29802243 29886455))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15207263 15207263) (.lf 16514381 16556280)) (.spT (.lf 15201273 15201273) (.lf 16506322 16548220))) (.lf 21852443 21852443)) (.spT (.spC (.spT (.lf 15195312 15195312) (.lf 16506318 16545626)) (.spT (.lf 15189381 15189381) (.lf 16498262 16537570))) (.lf 21835309 21835309))) (.spC (.spT (.lf 27170986 27170986) (.lf 29787726 29871940)) (.spT (.lf 27149682 27149682) (.lf 29758651 29842865)))) (.spT (.spC (.spT (.spC (.spT (.lf 15183480 15183480) (.lf 16490214 16530563)) (.spT (.lf 15177608 15177608) (.lf 16482166 16522515))) (.lf 21818346 21818346)) (.spT (.spC (.spT (.lf 15171766 15171766) (.lf 16482162 16519925)) (.spT (.lf 15165953 15165953) (.lf 16474118 16511881))) (.lf 21801552 21801552))) (.spC (.spT (.lf 27128590 27128590) (.lf 29744135 29820562)) (.spT (.lf 27107709 27107709) (.lf 29729618 29806046)))))) = true) ∧
    (evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15160169 15160169) (.lf 16466031 16506440)) (.spT (.lf 15154415 15154415) (.lf 16457995 16498404))) (.lf 21784926 21784926)) (.spT (.spC (.spT (.lf 15148689 15148689) (.lf 16449959 16489074)) (.spT (.lf 15142993 15142993) (.lf 16449959 16489074))) (.lf 21768468 21768468))) (.spC (.spT (.lf 27087037 27087037) (.lf 29686019 29772785)) (.spT (.lf 27066573 27066573) (.lf 29671524 29758290)))) (.spT (.spC (.spT (.spC (.spT (.lf 15137325 15137325) (.lf 16441934 16482369)) (.spT (.lf 15131687 15131687) (.lf 16433910 16474344))) (.lf 21752178 21752178)) (.spT (.spC (.spT (.lf 15126077 15126077) (.lf 16425885 16465028)) (.spT (.lf 15120497 15120497) (.lf 16425885 16457008))) (.lf 21736053 21736053))) (.spC (.spT (.lf 27046318 27046318) (.lf 29657050 29729299)) (.spT (.lf 27026268 27026268) (.lf 29628102 29714825))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15114945 15114945) (.lf 16417838 16450285)) (.spT (.lf 15109421 15109421) (.lf 16409825 16450285))) (.lf 21720093 21720093)) (.spT (.spC (.spT (.lf 15103926 15103926) (.lf 16409809 16442272)) (.spT (.lf 15098460 15098460) (.lf 16401805 16434268))) (.lf 21704298 21704298))) (.spC (.spT (.lf 27006424 27006424) (.lf 29613586 29685814)) (.spT (.lf 26986785 26986785) (.lf 29584681 29656909)))) (.spT (.spC (.spT (.spC (.spT (.lf 15093022 15093022) (.lf 16393811 16426296)) (.spT (.lf 15087612 15087612) (.lf 16385811 16426296))) (.lf 21688667 21688667)) (.spT (.spC (.spT (.lf 15082231 15082231) (.lf 16385807 16417007)) (.spT (.lf 15076878 15076878) (.lf 16377810 16409010))) (.lf 21673198 21673198))) (.spC (.spT (.lf 26967349 26967349) (.lf 29570249 29642456)) (.spT (.lf 26948116 26948116) (.lf 29541386 29613593)))))) = true) := by sorry

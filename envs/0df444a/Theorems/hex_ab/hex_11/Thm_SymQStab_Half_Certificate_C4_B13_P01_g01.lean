-- Prove2me | Theorems.hex_ab.hex_11.Thm_SymQStab_Half_Certificate_C4_B13_P01_g01
-- name    : SymQStab.Half.Certificate.C4_B13_P01_g01
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:45:32.509225+00:00
-- url     : https://prove2.me/theorems/ab115ea7-a0e3-5d38-a5ad-8f20aa496a90
-- title:
--   Exact Check 4 witness trees for B13 P01, group 2
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B13_P01.lean#L191-L344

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

theorem SymQStab.Half.Certificate.C4_B13_P01_g01 :
    ((let xBot := (B.mul (SValPt (B.ofRat 1 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 16)) (B.ofRat 1 16)))) = true) ∧
    (evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 14948106 27172826) (.lf 19133576 34796360)) (.spT (.lf 14889829 27006736) (.lf 19058981 34600549))) (.spT (.spC (.lf 14802866 26782060) (.lf 14802866 26782060)) (.lf 18947669 34331521))) (.spC (.spT (.spC (.lf 14569078 26347298) (.lf 14569078 26347298)) (.lf 18836788 33999743)) (.spT (.spC (.lf 14470065 26070118) (.lf 14470065 26070118)) (.lf 18708771 33670556)))) (.spC (.spC (.spT (.spC (.lf 14371202 25811875) (.lf 14371202 25811875)) (.lf 18580948 33360386)) (.spT (.spC (.lf 14273344 25556003) (.lf 14273344 25556003)) (.lf 18454424 33053113))) (.spC (.spT (.spC (.lf 14046621 25294322) (.lf 14046621 25294322)) (.lf 18346607 32747631)) (.spT (.spC (.lf 13950880 25041430) (.spT (.lf 11961257 21255900) (.lf 14046247 24986935))) (.lf 18221557 32443938))))) (.spC (.spC (.spC (.spT (.spC (.lf 13879148 24811181) (.spT (.lf 11876672 21038762) (.lf 13946917 24743412))) (.lf 18127867 32175627)) (.spT (.spC (.spT (.lf 11841709 20925203) (.lf 13905860 24618947)) (.spT (.lf 11795811 20824985) (.lf 13851961 24504412))) (.lf 18021959 31893206))) (.spC (.spT (.spC (.spT (.lf 11737325 20723931) (.lf 13783281 24385115)) (.spT (.lf 11669085 20625014) (.lf 13703146 24264912))) (.lf 17863098 31628643)) (.spT (.spC (.spT (.lf 11600845 20510555) (.lf 13623011 24129167)) (.spT (.lf 11544530 20448764) (.lf 13556879 24049810))) (.lf 17689670 31368501)))) (.spC (.spC (.spT (.spC (.spT (.lf 11512636 20344724) (.lf 13519426 23935822)) (.spT (.lf 11479071 20236948) (.lf 13480010 23817576))) (.lf 17572223 31113953)) (.spT (.spC (.spT (.lf 11434319 20151483) (.lf 13427457 23718151)) (.spT (.lf 11395351 20052505) (.lf 13381696 23607018))) (.lf 17486672 30874409))) (.spC (.spT (.spC (.spT (.lf 11356555 19953502) (.lf 13336138 23495914)) (.spT (.lf 11219465 19755991) (.lf 13297144 23391928))) (.lf 17384675 30636427)) (.spT (.spC (.spT (.lf 11186649 19674179) (.lf 13258251 23299482)) (.spT (.lf 11153876 19581220) (.lf 13219408 23195902))) (.lf 17316899 30399210)))))) = true) ∧
    (evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11123529 19489419) (.lf 13183442 23094267)) (.spT (.lf 11090972 19397075) (.lf 13144856 22991372))) (.lf 17202390 30159909)) (.spT (.spC (.spT (.lf 11047733 19317813) (.lf 13093609 22898097)) (.spT (.lf 11015303 19225829) (.lf 13055174 22795603))) (.lf 17135324 29941945))) (.spC (.spT (.spC (.spT (.lf 10983031 19143180) (.lf 13016926 22702495)) (.spT (.lf 10950760 19064394) (.lf 12978678 22613251))) (.lf 17051655 29724699)) (.spT (.spC (.spT (.lf 10918855 18969635) (.lf 12940865 22508152)) (.spT (.lf 10897445 18887763) (.lf 12915491 22419343))) (.lf 16968638 29508855)))) (.spC (.spC (.spT (.spC (.spT (.lf 10865618 18815694) (.lf 12877769 22336959)) (.spT (.lf 10833629 18724960) (.lf 12839857 22235858))) (.lf 16902475 29310365)) (.spT (.spC (.spT (.lf 10796858 18650611) (.lf 12796277 22149593)) (.spT (.lf 10725965 18582732) (.lf 12771381 22074906))) (.lf 16820105 29096201))) (.spC (.spT (.spC (.spT (.lf 10744395 18493336) (.lf 12734098 21975316)) (.spT (.lf 10713040 18422980) (.lf 12696936 21894799))) (.lf 16738374 28899855)) (.spT (.spC (.spT (.lf 10681685 18344885) (.lf 12659774 21806542)) (.spT (.lf 10655657 18266947) (.lf 12628927 21720169))) (.lf 16673117 28704085))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10633485 18195330) (.lf 12602648 21641367)) (.spT (.lf 10592429 18111318) (.lf 12553990 21544049))) (.lf 16608896 28526598)) (.spT (.spC (.spT (.lf 10571581 18039932) (.lf 12529281 21465907)) (.spT (.lf 10502285 17973855) (.lf 12505046 21393204))) (.lf 16544144 28348530))) (.spC (.spT (.spC (.spT (.lf 10473008 17854605) (.lf 12470186 21313133)) (.spT (.lf 10447402 17783789) (.lf 12439697 21233861))) (.lf 16479644 28155029)) (.spT (.spC (.spT (.lf 10372087 17718130) (.lf 12407731 21159337)) (.spT (.lf 10351986 17646650) (.lf 12383685 21081187))) (.lf 16415396 27994409)))) (.spC (.spC (.spT (.spC (.spT (.lf 10322940 17582991) (.lf 12348937 21007891)) (.spT (.lf 10297651 17464606) (.lf 12318685 20929236))) (.lf 16351393 27802592)) (.spT (.spC (.spT (.lf 10271424 17399571) (.lf 12287311 20855377)) (.spT (.lf 10251479 17334705) (.lf 12263452 20783801))) (.lf 16287645 27643222))) (.spC (.spT (.spC (.spT (.lf 10231379 17268937) (.lf 12239406 20711270)) (.spT (.lf 10201579 17207665) (.lf 12203758 20639972))) (.lf 16224145 27484533)) (.spT (.spC (.spT (.lf 10181654 17147341) (.lf 12179922 20572944)) (.spT (.lf 10151941 17080325) (.lf 12144378 20495931))) (.lf 16176706 27326403)))))) = true) := by sorry

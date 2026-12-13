-- Prove2me | Theorems.hex_7b.hex_00.Thm_SymQStab_Half_Certificate_C4_B0d_P01_g04
-- name    : SymQStab.Half.Certificate.C4_B0d_P01_g04
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:04:39.764021+00:00
-- url     : https://prove2.me/theorems/7b00f707-950e-5dff-a13e-483008cf9242
-- title:
--   Exact Check 4 witness trees for B0d P01, group 5
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B0d_P01.lean#L796-L924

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

theorem SymQStab.Half.Certificate.C4_B0d_P01_g04 :
    (evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11457080 11457080) (.lf 12321249 12936111)) (.spT (.lf 11433527 11433527) (.lf 12303209 12912058))) (.lf 17312722 17312722)) (.spT (.spC (.spT (.lf 11410099 11410099) (.lf 12279191 12887284)) (.spT (.lf 11386795 11386795) (.lf 12255208 12857306))) (.lf 17270374 17270374))) (.spC (.spT (.lf 22006669 22006669) (.lf 23727588 24971695)) (.spT (.lf 21967929 21967929) (.lf 23692864 24936972)))) (.spT (.spC (.spT (.spC (.spT (.lf 11363613 11363613) (.lf 12228081 12841381)) (.spT (.lf 11340554 11340554) (.lf 12216128 12817475))) (.lf 17228510 17228510)) (.spT (.spC (.spT (.lf 11317615 11317615) (.lf 12192396 12798997)) (.spT (.lf 11294797 11294797) (.lf 12168559 12769201))) (.lf 17187120 17187120))) (.spC (.spT (.lf 21929663 21929663) (.lf 23658141 24894554)) (.spT (.lf 21891863 21891863) (.lf 23635082 24859966))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11272097 11272097) (.lf 12150754 12746907)) (.spT (.lf 11249516 11249516) (.lf 12126976 12723128))) (.lf 17146197 17146197)) (.spT (.spC (.spT (.lf 11227051 11227051) (.lf 12100470 12699858)) (.spT (.lf 11204703 11204703) (.lf 12082770 12676259))) (.lf 17105734 17105734))) (.spC (.spT (.lf 21854521 21854521) (.lf 23582694 24822031)) (.spT (.lf 21817631 21817631) (.lf 23559664 24787486)))) (.spT (.spC (.spT (.spC (.spT (.lf 11182470 11182470) (.lf 12059197 12655275)) (.spT (.lf 11160352 11160352) (.lf 12041541 12631733))) (.lf 17065724 17065724)) (.spT (.spC (.spT (.lf 11138347 11138347) (.lf 12018034 12608589)) (.spT (.lf 11116455 11116455) (.lf 11994561 12585116))) (.lf 17026159 17026159))) (.spC (.spT (.lf 21781186 21781186) (.lf 23525197 24747680)) (.spT (.lf 21745177 21745177) (.lf 23490770 24713253)))))) = true) ∧
    (evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11094675 11094675) (.lf 11982862 12570399)) (.spT (.lf 11073005 11073005) (.lf 11959458 12546995))) (.lf 16987033 16987033)) (.spT (.spC (.spT (.lf 11051446 11051446) (.lf 11938776 12526726)) (.spT (.lf 11029996 11029996) (.lf 11915549 12503499))) (.lf 16948339 16948339))) (.spC (.spT (.lf 21709599 21709599) (.lf 23463140 24675841)) (.spT (.lf 21674444 21674444) (.lf 23428837 24641538)))) (.spT (.spC (.spT (.spC (.spT (.lf 11008654 11008654) (.lf 11898049 12480328)) (.spT (.lf 10987420 10987420) (.lf 11874878 12457158))) (.lf 16910070 16910070)) (.spT (.spC (.spT (.lf 10966293 10966293) (.lf 11857515 12437824)) (.spT (.lf 10945272 10945272) (.lf 11834400 12414710))) (.lf 16872219 16872219))) (.spC (.spT (.lf 21639706 21639706) (.lf 23399460 24606239)) (.spT (.lf 21605379 21605379) (.lf 23365183 24571962))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10924355 10924355) (.lf 11822846 12397474)) (.spT (.lf 10903544 10903544) (.lf 11794038 12374428))) (.lf 16834781 16834781)) (.spT (.spC (.spT (.lf 10882835 10882835) (.lf 11776753 12351679)) (.spT (.lf 10862230 10862230) (.lf 11759510 12334436))) (.lf 16797748 16797748))) (.spC (.spT (.lf 21571456 21571456) (.lf 23331045 24532588)) (.spT (.lf 21537931 21537931) (.lf 23308272 24509815)))) (.spT (.spC (.spT (.spC (.spT (.lf 10841727 10841727) (.lf 11736587 12308635)) (.spT (.lf 10821325 10821325) (.lf 11713664 12285712))) (.lf 16761116 16761116)) (.spT (.spC (.spT (.lf 10801023 10801023) (.lf 11702169 12268858)) (.spT (.lf 10780821 10780821) (.lf 11679313 12251716))) (.lf 16724877 16724877))) (.spC (.spT (.lf 21504798 21504798) (.lf 23274112 24474649)) (.spT (.lf 21472050 21472050) (.lf 23251428 24440622)))))) = true) := by sorry

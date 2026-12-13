-- Prove2me | Theorems.hex_71.hex_c1.Thm_SymQStab_Half_Certificate_C4_B2b_P02_g05
-- name    : SymQStab.Half.Certificate.C4_B2b_P02_g05
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:38:20.274578+00:00
-- url     : https://prove2.me/theorems/71c1077a-fe2f-5c18-a100-d2ee1fa1980d
-- title:
--   Exact Check 4 witness trees for B2b P02, group 6
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B2b_P02.lean#L896-L934

import Definitions.hex_d1.hex_bf.Def_YuHalf_Cert_Data_C4_B2b_Base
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

theorem SymQStab.Half.Certificate.C4_B2b_P02_g05 :
    (evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 342240340 432108716) (.lf 377644514 480051867)) (.lf 380805497 483026910)) (.spC (.lf 520081581 680922359) (.lf 520081581 680922359))) (.spT (.spC (.lf 390966037 491768824) (.lf 394432731 495235517)) (.lf 539605889 697930115))) (.spC (.spT (.spC (.lf 403820382 503600962) (.lf 407000070 505985728)) (.lf 556798706 714196412)) (.spT (.spC (.lf 415829776 514779597) (.lf 419516937 517647389)) (.lf 573922476 730319169)))) = true) ∧
    (evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 654229332 884104501) (.lf 721908228 988442800)) (.spT (.lf 680561984 907690081) (.lf 747741922 1012841288))) (.spC (.lf 995569457 1440142228) (.lf 995569457 1440142228))) (.spT (.spC (.spT (.lf 702571401 928315276) (.lf 773583994 1037100526)) (.lf 787425457 1047866108)) (.lf 1061940754 1502983574))) = true) ∧
    (evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1235289466 1898401492) (.lf 1351427792 2135957158)) (.spT (.lf 1314985561 1967709847) (.lf 1438616682 2214972090))) (.spC (.lf 1785019132 3169108348) (.lf 1838892948 3210411608))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 16)) (B.ofRat 1 16)))) = true) := by sorry

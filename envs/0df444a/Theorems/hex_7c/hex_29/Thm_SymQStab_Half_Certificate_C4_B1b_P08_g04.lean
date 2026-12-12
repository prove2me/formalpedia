-- Prove2me | Theorems.hex_7c.hex_29.Thm_SymQStab_Half_Certificate_C4_B1b_P08_g04
-- name    : SymQStab.Half.Certificate.C4_B1b_P08_g04
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T22:42:09.426307+00:00
-- url     : https://prove2.me/theorems/7c29c790-95b7-5022-93ef-15b1a0e0fdfc
-- title:
--   Exact Check 4 witness trees for B1b P08, group 5
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B1b_P08.lean#L636-L679

import Definitions.hex_d4.hex_e0.Def_YuHalf_Cert_Data_C4_B1b_Base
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

theorem SymQStab.Half.Certificate.C4_B1b_P08_g04 :
    (evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 41815306 41815306) (.lf 46569154 47591778)) (.spT (.lf 41747950 41747950) (.lf 46523721 47523628))) (.spC (.spT (.lf 41681909 41681909) (.lf 46455571 47432805)) (.spT (.lf 41617171 41617171) (.lf 46387587 47342160)))) (.spC (.spC (.spT (.lf 41553722 41553722) (.lf 46319647 47274231)) (.spT (.lf 41491549 41491549) (.lf 46251829 47183807))) (.spC (.spT (.lf 41430642 41430642) (.lf 46206749 47116187)) (.spT (.lf 41370987 41370987) (.lf 46161669 47048568))))) (.spC (.spC (.spC (.spT (.lf 41312573 41312573) (.lf 46071166 46957942)) (.spT (.lf 41255389 41255389) (.lf 46026197 46890488))) (.spC (.spT (.lf 41199423 41199423) (.lf 45981172 46822990)) (.spT (.lf 41144666 41144666) (.lf 45913883 46755701)))) (.spC (.spC (.spT (.lf 41091107 41091107) (.lf 45869242 46688629)) (.spT (.lf 41038735 41038735) (.lf 45824469 46621471))) (.spC (.spT (.lf 40987540 40987540) (.lf 45779741 46554356)) (.spT (.lf 40937514 40937514) (.lf 45712713 46487329)))))) (.spC (.spC (.spC (.spC (.spT (.lf 40888647 40888647) (.lf 45670956 46423427)) (.spT (.lf 40840929 40840929) (.lf 45626377 46356559))) (.spC (.spT (.lf 40794352 40794352) (.lf 45581842 46289734)) (.spT (.lf 40748907 40748907) (.lf 45537350 46222997)))) (.spC (.spC (.spT (.lf 40704585 40704585) (.lf 45492901 46178548)) (.spT (.lf 40661380 40661380) (.lf 45448496 46111941))) (.spC (.spT (.lf 40619283 40619283) (.lf 45426326 46067611)) (.spT (.lf 40578285 40578285) (.lf 45381986 46001101))))) (.spC (.spC (.spC (.spT (.lf 40538381 40538381) (.lf 45337505 45956760)) (.spT (.lf 40499562 40499562) (.lf 45315367 45912485))) (.spC (.spT (.lf 40461821 40461821) (.lf 45271125 45846116)) (.spT (.lf 40425153 40425153) (.lf 45249020 45801906)))) (.spC (.spC (.spT (.lf 40389550 40389550) (.lf 45205047 45757986)) (.spT (.lf 40355006 40355006) (.lf 45182974 45713841))) (.spC (.spT (.lf 40321515 40321515) (.lf 45160933 45669749)) (.spT (.lf 40289070 40289070) (.lf 45116852 45625668))))))) = true) := by sorry

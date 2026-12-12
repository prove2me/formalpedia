-- Prove2me | Theorems.hex_c2.hex_84.Thm_SymQStab_Half_Certificate_C4_B10_P03_g04
-- name    : SymQStab.Half.Certificate.C4_B10_P03_g04
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T22:45:15.201995+00:00
-- url     : https://prove2.me/theorems/c2845cfc-6157-5e70-91ad-199745a17ecc
-- title:
--   Exact Check 4 witness trees for B10 P03, group 5
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B10_P03.lean#L801-L844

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

theorem SymQStab.Half.Certificate.C4_B10_P03_g04 :
    (evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39433213 41781863) (.lf 44667711 47278086)) (.spT (.lf 39520455 41694622) (.lf 44667711 47190844))) (.spC (.spT (.lf 39520436 41629268) (.lf 44667690 47125487)) (.spT (.lf 39539743 41626583) (.lf 44689511 47038203)))) (.spC (.spC (.spT (.lf 39539771 41561105) (.lf 44689543 46972729)) (.spT (.lf 39559078 41492999) (.lf 44711364 46907266))) (.spC (.spT (.lf 39559078 41405672) (.lf 44711364 46819939)) (.spT (.lf 39578403 41337500) (.lf 44733206 46754412))))) (.spC (.spC (.spC (.spT (.lf 39554041 41269069) (.lf 44755070 46688628)) (.spT (.lf 39597747 41203510) (.lf 44755070 46623069))) (.spC (.spT (.lf 39617063 41135350) (.lf 44776901 46557553)) (.spT (.lf 39548919 41067078) (.lf 44798776 46491929)))) (.spC (.spC (.spT (.lf 39568249 40998824) (.lf 44820672 46426328)) (.spT (.lf 39675153 41018102) (.lf 44842557 46360672))) (.spC (.spT (.lf 39694535 40949805) (.lf 44864463 46294985)) (.spT (.lf 39694535 40884085) (.lf 44864463 46229265)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39733130 40835222) (.lf 44908085 46185599)) (.spT (.lf 39752530 40766826) (.lf 44930012 46119816))) (.spC (.spT (.lf 39771931 40698409) (.lf 44951940 46054011)) (.spT (.lf 39791361 40651873) (.lf 44973900 46010092)))) (.spC (.spC (.spT (.lf 39810733 40583470) (.lf 44995796 45944297)) (.spT (.lf 39805646 40578254) (.lf 45039758 45900335))) (.spC (.spT (.lf 39869107 40553661) (.lf 45061772 45834337)) (.spT (.lf 39888584 40507054) (.lf 45083785 45790310))))) (.spC (.spC (.spC (.spT (.lf 39927367 40458179) (.lf 45127620 45746572)) (.spT (.lf 39946872 40389458) (.lf 45149666 45680435))) (.spC (.spT (.lf 39985911 40340121) (.lf 45193789 45636268)) (.spT (.lf 40005445 40293377) (.lf 45215867 45592112)))) (.spC (.spC (.spT (.lf 40044456 40244065) (.lf 45259959 45547966)) (.spT (.lf 40039338 40238905) (.lf 45304180 45503746))) (.spC (.spT (.lf 40122744 40233782) (.lf 45348444 45459482)) (.spT (.lf 40142345 40186922) (.lf 45370597 45415174))))))) = true) := by sorry

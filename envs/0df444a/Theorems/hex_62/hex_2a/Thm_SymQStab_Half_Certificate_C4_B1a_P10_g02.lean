-- Prove2me | Theorems.hex_62.hex_2a.Thm_SymQStab_Half_Certificate_C4_B1a_P10_g02
-- name    : SymQStab.Half.Certificate.C4_B1a_P10_g02
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T22:07:08.175078+00:00
-- url     : https://prove2.me/theorems/622a9534-1bca-5f51-b727-9e10d97ac342
-- title:
--   Exact Check 4 witness trees for B1a P10, group 3
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B1a_P10.lean#L351-L379

import Definitions.hex_eb.hex_86.Def_YuHalf_Cert_Data_C4_B1a_Base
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

theorem SymQStab.Half.Certificate.C4_B1a_P10_g02 :
    (evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 761623203 789779991) (.lf 840411810 873492887)) (.spT (.lf 750399075 769641835) (.lf 829814959 852299184))) (.spC (.lf 1143856115 1188922803) (.lf 1137153833 1175518240))) (.spT (.spC (.spT (.lf 745575062 757025939) (.lf 823591007 837454748)) (.spT (.lf 744770774 749001872) (.lf 823591007 827822105))) (.lf 1129752256 1145031025))) = true) ∧
    (evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1434518059 1505590858) (.lf 1711570903 1810348986)) (.spT (.lf 1424615186 1448227863) (.lf 1704641587 1735905258))) (.spC (.spT (.lf 1969669430 2100002846) (.spC (.lf 2210770044 2373795069) (.lf 2210770044 2373795069))) (.spT (.lf 1967496886 2008214867) (.lf 2217013123 2267957180)))) = true) := by sorry

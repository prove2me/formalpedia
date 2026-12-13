-- Prove2me | Theorems.hex_ce.hex_18.Thm_SymQStab_Half_Certificate_C2_B9_P03_g01
-- name    : SymQStab.Half.Certificate.C2_B9_P03_g01
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T22:54:42.003959+00:00
-- url     : https://prove2.me/theorems/ce18683f-cb30-5530-aace-2ee3bdd1a433
-- title:
--   Exact Check 2 witness trees for B9 P03, group 2
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed dyadic boxes of the two-point inequality (Appendix F.3). The equalities give the leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C2_B9_P03.lean#L118-L131

import Definitions.hex_3f.hex_6a.Def_YuHalf_Cert_Data_C2_B9_Base

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval
open YuHalf.Cert.Data

theorem SymQStab.Half.Certificate.C2_B9_P03_g01 :
    (evalC2Tree fn4b_B9 ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423285510358553161031652539891712, 0, true⟩ ⟨6277101735386680763835789423285663892132252089557727576064, 0, true⟩ ⟨6277101735386680763835789423210201717302811903267027919305, 0, true⟩ ⟨6277101735386680763835789423210300752505954733689019849243, 0, true⟩
      (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)))) (.spZ (.spY (.lf 3) (.lf 3)) (.lf 3))) = true) ∧
    (evalC2Tree fn4b_B9 ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423285356824974069973747352207360, 0, true⟩ ⟨6277101735386680763835789423285663892132252089557727576064, 0, true⟩ ⟨6277101735386680763835789423210300752505954733689019849243, 0, true⟩ ⟨6277101735386680763835789423210399787709097564111011779182, 0, true⟩
      (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spY (.lf 3) (.lf 3))) (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.spX (.lf 2) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.spX (.lf 2) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.spX (.lf 2) (.lf 2)))) (.lf 3)))) (.spY (.lf 3) (.lf 3)))) = true) ∧
    (evalC2Tree fn4b_B9 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423285356824974069973747352207360, 0, true⟩ ⟨6277101735386680763835789423285663892132252089557727576064, 0, true⟩ ⟨6277101735386680763835789423210201717302811903267027919305, 0, true⟩ ⟨6277101735386680763835789423210399787709097564111011779182, 0, true⟩
      (.spZ (.spZ (.spY (.lf 3) (.spY (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3))) (.spY (.spY (.lf 3) (.lf 3)) (.spZ (.lf 3) (.lf 3)))) = true) := by sorry

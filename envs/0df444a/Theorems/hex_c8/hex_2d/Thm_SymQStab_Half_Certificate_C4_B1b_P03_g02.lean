-- Prove2me | Theorems.hex_c8.hex_2d.Thm_SymQStab_Half_Certificate_C4_B1b_P03_g02
-- name    : SymQStab.Half.Certificate.C4_B1b_P03_g02
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:47:39.881665+00:00
-- url     : https://prove2.me/theorems/c82d90d7-13eb-5fb4-addc-34187dba27be
-- title:
--   Exact Check 4 witness trees for B1b P03, group 3
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B1b_P03.lean#L406-L494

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

theorem SymQStab.Half.Certificate.C4_B1b_P03_g02 :
    (evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39257860 39257860) (.lf 42152266 46280250)) (.spT (.lf 39138540 39138540) (.lf 42049506 46156938))) (.spC (.spT (.lf 39024064 39024064) (.lf 41967458 46033906)) (.spT (.lf 38914215 38914215) (.lf 41885570 45911075)))) (.spC (.spC (.spT (.lf 38808786 38808786) (.lf 41803841 45829425)) (.spT (.lf 38707581 38707581) (.lf 41722273 45707072))) (.spC (.spT (.lf 38610418 38610418) (.lf 41640913 45625762)) (.spT (.lf 38517123 38517123) (.lf 41579945 45524149))))) (.spC (.spC (.spC (.spT (.lf 38427533 38427533) (.lf 41519702 45443789)) (.spT (.lf 38341494 38341494) (.lf 41458942 45362775))) (.spC (.spT (.lf 38258859 38258859) (.lf 41398280 45281899)) (.spT (.lf 38179490 38179490) (.lf 41337668 45201083)))) (.spC (.spC (.spT (.lf 38103257 38103257) (.lf 41277321 45120659)) (.spT (.lf 38030034 38030034) (.lf 41216915 45060254))) (.spC (.spT (.lf 37959705 37959705) (.lf 41156587 44979791)) (.spT (.lf 37892156 37892156) (.lf 41116395 44919503)))))) (.spC (.spC (.spC (.spC (.spT (.lf 37827283 37827283) (.lf 41077432 44861093)) (.spT (.lf 37764984 37764984) (.lf 41037337 44800951))) (.spC (.spT (.lf 37705164 37705164) (.lf 40997281 44740847)) (.spT (.lf 37647730 37647730) (.lf 40957264 44680822)))) (.spC (.spC (.spT (.lf 37592596 37592596) (.lf 40917364 44640971)) (.spT (.lf 37539679 37539679) (.lf 40897385 44581033))) (.spC (.spT (.lf 37488901 37488901) (.lf 40857456 44541114)) (.spT (.lf 37440184 37440184) (.lf 40837506 44501214))))) (.spC (.spC (.spC (.spT (.lf 37393459 37393459) (.lf 40797819 44441675)) (.spT (.lf 37348656 37348656) (.lf 40777908 44421764))) (.spC (.spT (.lf 37305710 37305710) (.lf 40757997 44381951)) (.spT (.lf 37264557 37264557) (.lf 40718214 44322276)))) (.spC (.spC (.spT (.lf 37225139 37225139) (.lf 40698341 44302385)) (.spT (.lf 37187397 37187397) (.lf 40678469 44262640))) (.spC (.spT (.lf 37151277 37151277) (.lf 40658616 44222925)) (.spT (.lf 37116726 37116726) (.lf 40638764 44203072))))))) = true) ∧
    (evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 37083695 37083695) (.lf 40622827 44168285)) (.spT (.lf 37052134 37052134) (.lf 40622827 44148450))) (.spC (.spT (.lf 37021997 37021997) (.lf 40603002 44128634)) (.spT (.lf 36993241 36993241) (.lf 40583176 44088983)))) (.spC (.spC (.spT (.lf 36965822 36965822) (.lf 40583195 44069234)) (.spT (.lf 36939700 36939700) (.lf 40563379 44049418))) (.spC (.spT (.lf 36914835 36914835) (.lf 40563389 44029622)) (.spT (.lf 36891191 36891191) (.lf 40543583 44009815))))) (.spC (.spC (.spC (.spT (.lf 36868729 36868729) (.lf 40543602 43990096)) (.spT (.lf 36847417 36847417) (.lf 40543602 43970299))) (.spC (.spT (.lf 36827219 36827219) (.lf 40543592 43970290)) (.spT (.lf 36808105 36808105) (.lf 40523805 43950503)))) (.spC (.spC (.spT (.lf 36790042 36790042) (.lf 40523815 43930725)) (.spT (.lf 36773001 36773001) (.lf 40523815 43930725))) (.spC (.spT (.lf 36756954 36756954) (.lf 40523815 43910938)) (.spT (.lf 36741872 36741872) (.lf 40523815 43891151)))))) (.spC (.spC (.spC (.spC (.spT (.lf 36727729 36727729) (.lf 40523776 43891151)) (.spT (.lf 36714499 36714499) (.lf 40523776 43891151))) (.spC (.spT (.lf 36702157 36702157) (.lf 40523776 43871364)) (.spT (.lf 36690679 36690679) (.lf 40523776 43871364)))) (.spC (.spC (.spT (.lf 36680043 36680043) (.lf 40543563 43871374)) (.spT (.lf 36670225 36670225) (.lf 40543563 43871374))) (.spC (.spT (.lf 36661205 36661205) (.lf 40543563 43851577)) (.spT (.lf 36652961 36652961) (.lf 40543563 43851577))))) (.spC (.spC (.spC (.spT (.lf 36645473 36645473) (.lf 40563379 43851558)) (.spT (.lf 36638722 36638722) (.lf 40563379 43851558))) (.spC (.spT (.lf 36632689 36632689) (.lf 40563370 43851558)) (.spT (.lf 36627356 36627356) (.lf 40583186 43851558)))) (.spC (.spC (.spT (.lf 36622706 36622706) (.lf 40583186 43851558)) (.spT (.lf 36618721 36618721) (.lf 40603002 43851558))) (.spC (.spT (.lf 36615385 36615385) (.lf 40603011 43851558)) (.spT (.lf 36612682 36612682) (.lf 40603011 43871383))))))) = true) := by sorry

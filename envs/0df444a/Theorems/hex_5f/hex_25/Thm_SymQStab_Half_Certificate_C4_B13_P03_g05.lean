-- Prove2me | Theorems.hex_5f.hex_25.Thm_SymQStab_Half_Certificate_C4_B13_P03_g05
-- name    : SymQStab.Half.Certificate.C4_B13_P03_g05
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:25:55.538461+00:00
-- url     : https://prove2.me/theorems/5f259a66-3d60-52cf-ba97-c406b3c2d353
-- title:
--   Exact Check 4 witness trees for B13 P03, group 6
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B13_P03.lean#L791-L849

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

theorem SymQStab.Half.Certificate.C4_B13_P03_g05 :
    (evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 116389488 131378188) (.lf 136677563 154869645)) (.spT (.lf 116048835 129846816) (.lf 136277532 153269517))) (.spC (.spT (.lf 115936610 129475143) (.lf 136145744 151811554)) (.spT (.lf 115823501 128168683) (.lf 136012919 150483303)))) (.spC (.spC (.spT (.lf 115823060 126837920) (.lf 136012400 149152455)) (.spT (.lf 115709951 125531466) (.lf 135879576 147824209))) (.spC (.spT (.lf 115709951 124871484) (.lf 135879576 146633448)) (.spT (.lf 115823060 123787615) (.lf 156201741 167354087))))) (.spC (.spC (.spC (.spT (.lf 115932861 122716774) (.lf 156349821 166324547)) (.spT (.lf 115779916 121964513) (.lf 156502507 165082550))) (.spC (.spT (.lf 116006270 121389781) (.lf 157075156 164058754)) (.spT (.lf 116233066 120413775) (.lf 157115041 162898965)))) (.spC (.spC (.spT (.lf 116728034 119904041) (.lf 157689936 162204567)) (.spT (.lf 117070680 119305720) (.lf 157884312 161193395))) (.spC (.spT (.lf 117257203 118689073) (.lf 158768949 160470375)) (.spT (.lf 117871750 118222491) (.lf 159235002 159856091)))))) = true) ∧
    (evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 217660440 245531247) (.lf 217660440 245531247)) (.lf 298275418 338238472)) (.spT (.spC (.lf 217235322 241085221) (.lf 217023179 240236645)) (.lf 297692849 331599938))) (.spC (.spT (.spC (.lf 217023592 237106438) (.lf 216811655 236046752)) (.lf 297402700 325523457)) (.spT (.spC (.lf 217023592 233594263) (.spT (.lf 196677630 210916993) (.lf 217023592 232534577))) (.lf 297402700 320001804)))) (.spC (.spC (.spT (.spC (.spT (.lf 196863707 209093718) (.lf 217228918 230731754)) (.spT (.lf 197152364 208000473) (.lf 217547436 229245340))) (.lf 297975064 315079901)) (.spT (.spC (.spT (.lf 197653780 206479367) (.lf 217865953 227755339)) (.spT (.lf 197923997 205361545) (.lf 218398893 226476282))) (.lf 299141307 311715132))) (.spC (.spT (.spC (.spT (.lf 198405095 204215896) (.lf 218929760 225168158)) (.spT (.lf 198987497 203190625) (.lf 219572411 223989965))) (.lf 300601969 308121702)) (.spT (.spC (.spT (.lf 199784954 202273554) (.lf 220215062 222918716)) (.spT (.lf 200567657 201329930) (.lf 221077805 222055974))) (.lf 302662904 305094954))))) = true) := by sorry

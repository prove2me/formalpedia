-- Prove2me | Theorems.hex_73.hex_ed.Thm_SymQStab_Half_Certificate_C4_B0c_P11_g03
-- name    : SymQStab.Half.Certificate.C4_B0c_P11_g03
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T22:13:14.402001+00:00
-- url     : https://prove2.me/theorems/73ed3582-7793-5293-91ab-24f58dda9776
-- title:
--   Exact Check 4 witness trees for B0c P11, group 4
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B0c_P11.lean#L906-L969

import Definitions.hex_a5.hex_b7.Def_YuHalf_Cert_Data_C4_B0c_Base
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

theorem SymQStab.Half.Certificate.C4_B0c_P11_g03 :
    (evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14991481 14991481) (.lf 16248589 16337760)) (.spT (.lf 14987428 14987428) (.lf 16248589 16329826))) (.lf 21543702 21543702)) (.spT (.spC (.spT (.lf 14983400 14983400) (.lf 16240656 16329836)) (.spT (.lf 14979398 14979398) (.lf 16240656 16321910))) (.lf 21532124 21532124))) (.spC (.spT (.lf 26787102 26787102) (.lf 29308305 29469289)) (.spT (.lf 26772706 26772706) (.lf 29294002 29454985)))) (.spT (.spC (.spT (.spC (.spT (.lf 14975422 14975422) (.lf 16232729 16314021)) (.spT (.lf 14971471 14971471) (.lf 16232729 16314021))) (.lf 21520693 21520693)) (.spT (.spC (.spT (.lf 14967545 14967545) (.lf 16224803 16306104)) (.spT (.lf 14963645 14963645) (.lf 16224803 16306104))) (.lf 21509410 21509410))) (.spC (.spT (.lf 26758494 26758494) (.lf 29279698 29440650)) (.spT (.lf 26744464 26744464) (.lf 29265408 29426360))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14959771 14959771) (.lf 16216881 16298207)) (.spT (.lf 14955922 14955922) (.lf 16216881 16298207))) (.lf 21498272 21498272)) (.spT (.spC (.spT (.lf 14952098 14952098) (.lf 16208963 16290298)) (.spT (.lf 14948299 14948299) (.lf 16208963 16290298))) (.lf 21487281 21487281))) (.spC (.spT (.lf 26730616 26730616) (.lf 29251112 29412020)) (.spT (.lf 26716949 26716949) (.lf 29236836 29383468)))) (.spT (.spC (.spT (.spC (.spT (.lf 14944526 14944526) (.lf 16201044 16281138)) (.spT (.lf 14940778 14940778) (.lf 16201044 16281138))) (.lf 21476434 21476434)) (.spT (.spC (.spT (.lf 14937055 14937055) (.lf 16193137 16273236)) (.spT (.lf 14933357 14933357) (.lf 16193137 16273236))) (.lf 21465733 21465733))) (.spC (.spT (.lf 26703463 26703463) (.lf 29222546 29369161)) (.spT (.lf 26690156 26690156) (.lf 29208284 29354899)))))) = true) := by sorry

-- Prove2me | Theorems.hex_83.hex_71.Thm_SymQStab_Half_Certificate_C4_B7_P03_g04
-- name    : SymQStab.Half.Certificate.C4_B7_P03_g04
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:06:02.458812+00:00
-- url     : https://prove2.me/theorems/8371ab8f-3b34-57f6-bb08-697941af49f7
-- title:
--   Exact Check 4 witness trees for B7 P03, group 5
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B7_P03.lean#L786-L869

import Definitions.hex_ce.hex_48.Def_YuHalf_Cert_Data_C4_B7_Base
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

theorem SymQStab.Half.Certificate.C4_B7_P03_g04 :
    (evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16911813 18525403) (.lf 19634577 21516608)) (.spT (.lf 16933657 18509197) (.lf 19615458 21497490))) (.lf 30540466 33420476)) (.spT (.spC (.spT (.lf 16857002 18472990) (.lf 19615421 21461277)) (.spT (.lf 16917137 18456800) (.lf 19596321 21442177))) (.lf 30510670 33353532))) (.spC (.spT (.spC (.spT (.lf 16840557 18420664) (.lf 19596284 21406036)) (.spT (.lf 16900632 18404490) (.lf 19577203 21386955))) (.lf 30480903 33286688)) (.spT (.spC (.spT (.lf 16824111 18387365) (.lf 19577147 21369821)) (.spT (.lf 16824111 18368303) (.lf 19577147 21350759))) (.lf 30451137 33219809)))) (.spC (.spC (.spT (.spC (.spT (.lf 16817673 18332454) (.lf 19569656 21313769)) (.spT (.lf 16817673 18313306) (.lf 19569656 21294620))) (.lf 30338673 33058306)) (.spT (.spC (.spT (.lf 16869349 18297899) (.lf 19540966 21274843)) (.spT (.lf 16869349 18335953) (.lf 19540966 21236565))) (.lf 30323866 32994509))) (.spC (.spT (.spC (.spT (.lf 16793066 18242771) (.lf 19541022 21219724)) (.spT (.lf 16852891 18302821) (.lf 19521901 21200604))) (.lf 30294282 32927956)) (.spT (.spC (.spT (.lf 16852132 18283166) (.lf 19521021 21180817)) (.spT (.lf 16843903 18255985) (.lf 19511490 21152222))) (.lf 30279490 32864222))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16836385 18233194) (.lf 19502781 21128138)) (.spT (.lf 16836385 18214111) (.lf 19502781 21109055))) (.lf 30283607 32794375)) (.spT (.spC (.spT (.lf 16827370 18195653) (.lf 19492338 21089047)) (.spT (.lf 16819153 18168512) (.lf 19482820 21060494))) (.lf 30234997 32745766))) (.spC (.spT (.spC (.spT (.lf 16819943 18151376) (.lf 19483735 21043492)) (.spT (.lf 16811714 18124194) (.lf 19474203 21014896))) (.lf 30254033 32679272)) (.spT (.spC (.spT (.lf 16810933 18107152) (.lf 19473297 20997719)) (.spT (.lf 16802728 18089555) (.lf 19463794 20978712))) (.lf 30239260 32627865)))) (.spC (.spC (.spT (.spC (.spT (.lf 16794564 18061726) (.lf 19454336 20949479)) (.spT (.lf 16794564 18042728) (.lf 19454336 20930481))) (.lf 30224567 32564475)) (.spT (.spC (.spT (.lf 16786363 18027963) (.lf 19444837 20914306)) (.spT (.lf 16786363 18008974) (.lf 19444837 20895317))) (.lf 30209809 32464626))) (.spC (.spT (.spC (.spT (.lf 16778163 17981073) (.lf 19435338 20866006)) (.spT (.lf 16778163 17962093) (.lf 19435338 20847026))) (.lf 30195051 32401194)) (.spT (.spC (.spT (.lf 16769974 17946338) (.lf 19425853 20829862)) (.spT (.lf 16769974 17927367) (.lf 19425853 20810892))) (.lf 30180315 32349936)))))) = true) := by sorry

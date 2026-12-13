-- Prove2me | Theorems.hex_50.hex_1b.Thm_SymQStab_Half_Certificate_cover_C4_B2b
-- name    : SymQStab.Half.Certificate.cover_C4_B2b
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:41:53.018013+00:00
-- url     : https://prove2.me/theorems/501bad52-1dcd-5fc6-92ac-bac869f06c07
-- title:
--   Strict compact Cauchy–Schwarz certificate, band 2b
-- statement:
--   On this correlation band, the strict interval checks cover the support region of the two-variable Cauchy–Schwarz comparison in Appendix F.6. Each of the three sections of the support region is tiled by validated rectangles with the released interval endpoints.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B2b.lean

import Definitions.hex_d1.hex_bf.Def_YuHalf_Cert_Data_C4_B2b_Base

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
open YuHalf.Cert.Check4Eval YuHalf.Cert.Data

theorem SymQStab.Half.Certificate.cover_C4_B2b : C4BandHolds bandC4_B2b := by sorry

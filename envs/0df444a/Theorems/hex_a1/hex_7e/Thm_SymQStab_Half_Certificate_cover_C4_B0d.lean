-- Prove2me | Theorems.hex_a1.hex_7e.Thm_SymQStab_Half_Certificate_cover_C4_B0d
-- name    : SymQStab.Half.Certificate.cover_C4_B0d
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:08:11.572668+00:00
-- url     : https://prove2.me/theorems/a17e317d-b543-55a7-b57f-59cf75907c0a
-- title:
--   Strict compact Cauchy–Schwarz certificate, band 0d
-- statement:
--   On this correlation band, the strict interval checks cover the support region of the two-variable Cauchy–Schwarz comparison in Appendix F.6. Each of the three sections of the support region is tiled by validated rectangles with the released interval endpoints.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B0d.lean

import Definitions.hex_eb.hex_5b.Def_YuHalf_Cert_Data_C4_B0d_Base

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
open YuHalf.Cert.Check4Eval YuHalf.Cert.Data

theorem SymQStab.Half.Certificate.cover_C4_B0d : C4BandHolds bandC4_B0d := by sorry

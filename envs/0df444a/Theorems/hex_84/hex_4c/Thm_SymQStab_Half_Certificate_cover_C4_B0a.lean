-- Prove2me | Theorems.hex_84.hex_4c.Thm_SymQStab_Half_Certificate_cover_C4_B0a
-- name    : SymQStab.Half.Certificate.cover_C4_B0a
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:36:50.657283+00:00
-- url     : https://prove2.me/theorems/844c5055-56c3-54aa-95c6-28d7b56268dc
-- title:
--   Strict compact Cauchy–Schwarz certificate, band 0a
-- statement:
--   On this correlation band, the strict interval checks cover the support region of the two-variable Cauchy–Schwarz comparison in Appendix F.6. Each of the three sections of the support region is tiled by validated rectangles with the released interval endpoints.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B0a.lean

import Definitions.hex_be.hex_ca.Def_YuHalf_Cert_Data_C4_B0a_Base

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
open YuHalf.Cert.Check4Eval YuHalf.Cert.Data

theorem SymQStab.Half.Certificate.cover_C4_B0a : C4BandHolds bandC4_B0a := by sorry

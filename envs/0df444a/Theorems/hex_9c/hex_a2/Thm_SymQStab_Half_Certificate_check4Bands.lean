-- Prove2me | Theorems.hex_9c.hex_a2.Thm_SymQStab_Half_Certificate_check4Bands
-- name    : SymQStab.Half.Certificate.check4Bands
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:56:03.796427+00:00
-- url     : https://prove2.me/theorems/9ca21aea-4e60-59ee-ba7a-9ce5ca814260
-- title:
--   Strict compact Cauchy–Schwarz certificate for all correlation bands
-- statement:
--   Every one of the 19 correlation bands in Appendix F.6 has a validated Check 4 rectangle cover. It certifies the strict Cauchy–Schwarz comparison on the compact part of the induction region.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Check4All.lean

import Definitions.hex_a2.hex_0a.Def_YuHalf_Cert_Check4Eval

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
open YuHalf.Cert.KernelEval YuHalf.Cert.Check4Eval

theorem SymQStab.Half.Certificate.check4Bands (i : Fin 19) :
    C4BandHolds (allBands.get (i.cast rfl)) := by sorry

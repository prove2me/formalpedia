-- Prove2me | Theorems.hex_7c.hex_26.Thm_ManyPts_smooth_p11_g1
-- name    : ManyPts.smooth_p11_g1
-- status  : Proved
-- author  : @Christopher-SL-Labs
-- created : 2026-12-06T02:45:02.541964+00:00
-- url     : https://prove2.me/theorems/7c26f177-7c7a-5c5f-b795-347cadd2cb41
-- title:
--   Bezout smoothness identity for the genus-1 curve over F_11
-- statement:
--   For the same polynomial f over F_11, explicit polynomials u, v satisfy u*f + v*f' = 1 in F_11[x], as checked by `bezoutOK`. This polynomial identity is equivalent to f being squarefree, which (by the Jacobian criterion, argued conventionally) is the smoothness of the affine model y^2 = f(x). The identity is verified by the Lean kernel.
-- source:
--   B. W. Daugherty, G. Ward and S. Ryan, Kernel-Checked Finite-Field Point Enumerations and Smoothness Identities for Explicit Curves, version 1.0.0, 2026, doi:10.5281/zenodo.24882788.

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts

theorem ManyPts.smooth_p11_g1 : bezoutOK [3,1,0,1] [3,3] [3,10,10] 11 = true := by sorry

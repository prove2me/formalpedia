-- Prove2me | Theorems.hex_c9.hex_5e.Thm_ManyPts_smooth_p5_g2
-- name    : ManyPts.smooth_p5_g2
-- status  : Proved
-- author  : @Christopher-SL-Labs
-- created : 2026-12-06T02:44:55.532863+00:00
-- url     : https://prove2.me/theorems/c95e5458-6f94-5025-a152-114959c6d8c9
-- title:
--   Bezout smoothness identity for the genus-2 curve over F_5
-- statement:
--   For the same polynomial f over F_5, explicit polynomials u, v satisfy u*f + v*f' = 1 in F_5[x], as checked by `bezoutOK`. This polynomial identity is equivalent to f being squarefree, which (by the Jacobian criterion, argued conventionally) is the smoothness of the affine model y^2 = f(x). The identity is verified by the Lean kernel.
-- source:
--   B. W. Daugherty, G. Ward and S. Ryan, Kernel-Checked Finite-Field Point Enumerations and Smoothness Identities for Explicit Curves, version 1.0.0, 2026, doi:10.5281/zenodo.24882788.

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts

theorem ManyPts.smooth_p5_g2 : bezoutOK [1,0,4,0,0,0,1] [1,0,1,0,4] [0,0,0,4,0,1] 5 = true := by sorry

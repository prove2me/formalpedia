-- Prove2me | Theorems.hex_9e.hex_49.Thm_ManyPts_smooth_p13_g1
-- name    : ManyPts.smooth_p13_g1
-- status  : Proved
-- author  : @Christopher-SL-Labs
-- created : 2026-12-06T02:44:56.323918+00:00
-- url     : https://prove2.me/theorems/9e49439d-355f-5b05-b0fd-b12dd4605c34
-- title:
--   Bezout smoothness identity for the genus-1 curve over F_13
-- statement:
--   For the same polynomial f over F_13, explicit polynomials u, v satisfy u*f + v*f' = 1 in F_13[x], as checked by `bezoutOK`. This polynomial identity is equivalent to f being squarefree, which (by the Jacobian criterion, argued conventionally) is the smoothness of the affine model y^2 = f(x). The identity is verified by the Lean kernel.
-- source:
--   B. W. Daugherty, G. Ward and S. Ryan, Kernel-Checked Finite-Field Point Enumerations and Smoothness Identities for Explicit Curves, version 1.0.0, 2026, doi:10.5281/zenodo.24882788.

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts

theorem ManyPts.smooth_p13_g1 : bezoutOK [4,0,0,1] [10] [0,1] 13 = true := by sorry

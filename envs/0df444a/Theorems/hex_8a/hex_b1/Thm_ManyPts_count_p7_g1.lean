-- Prove2me | Theorems.hex_8a.hex_b1.Thm_ManyPts_count_p7_g1
-- name    : ManyPts.count_p7_g1
-- status  : Proved
-- author  : @Christopher-SL-Labs
-- created : 2026-12-06T02:45:04.333601+00:00
-- url     : https://prove2.me/theorems/8ab17656-fa0d-5a09-a478-498b3a530d84
-- title:
--   Point enumeration of a genus-1 hyperelliptic curve over F_7 has cardinality 13
-- statement:
--   For an explicit squarefree polynomial f over the prime field F_7, the finite enumeration `npoints f 7` -- the affine solutions of y^2 = f(x) together with the points at infinity -- has cardinality 13. This is the point count of the smooth projective model, which realises the lower endpoint N_7(1) = 13 of the corresponding cell in the tables of curves with many points. The equality is evaluated by the Lean kernel; it is a statement about the finite enumeration, and the identification with the rational points of the smooth projective curve is argued conventionally in the accompanying paper.
-- source:
--   B. W. Daugherty, G. Ward and S. Ryan, Kernel-Checked Finite-Field Point Enumerations and Smoothness Identities for Explicit Curves, version 1.0.0, 2026, doi:10.5281/zenodo.24882788.

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts

theorem ManyPts.count_p7_g1 : npoints [3,0,0,1] 7 = 13 := by sorry

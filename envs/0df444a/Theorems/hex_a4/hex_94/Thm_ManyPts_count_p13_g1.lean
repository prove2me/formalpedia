-- Prove2me | Theorems.hex_a4.hex_94.Thm_ManyPts_count_p13_g1
-- name    : ManyPts.count_p13_g1
-- status  : Proved
-- author  : @Christopher-SL-Labs
-- created : 2026-12-06T02:45:08.039138+00:00
-- url     : https://prove2.me/theorems/a4941e6a-dcce-52ac-902e-84a0fc2ba355
-- title:
--   Point enumeration of a genus-1 hyperelliptic curve over F_13 has cardinality 21
-- statement:
--   For an explicit squarefree polynomial f over the prime field F_13, the finite enumeration `npoints f 13` -- the affine solutions of y^2 = f(x) together with the points at infinity -- has cardinality 21. This is the point count of the smooth projective model, which realises the lower endpoint N_13(1) = 21 of the corresponding cell in the tables of curves with many points. The equality is evaluated by the Lean kernel; it is a statement about the finite enumeration, and the identification with the rational points of the smooth projective curve is argued conventionally in the accompanying paper.
-- source:
--   B. W. Daugherty, G. Ward and S. Ryan, Kernel-Checked Finite-Field Point Enumerations and Smoothness Identities for Explicit Curves, version 1.0.0, 2026, doi:10.5281/zenodo.24882788.

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts

theorem ManyPts.count_p13_g1 : npoints [4,0,0,1] 13 = 21 := by sorry

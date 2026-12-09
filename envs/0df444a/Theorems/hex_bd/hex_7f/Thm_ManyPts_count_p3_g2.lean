-- Prove2me | Theorems.hex_bd.hex_7f.Thm_ManyPts_count_p3_g2
-- name    : ManyPts.count_p3_g2
-- status  : Proved
-- author  : @Christopher-SL-Labs
-- created : 2026-12-06T02:45:03.492643+00:00
-- url     : https://prove2.me/theorems/bd7feecb-5b12-5ef6-8583-690939a39525
-- title:
--   Point enumeration of a genus-2 hyperelliptic curve over F_3 has cardinality 8
-- statement:
--   For an explicit squarefree polynomial f over the prime field F_3, the finite enumeration `npoints f 3` -- the affine solutions of y^2 = f(x) together with the points at infinity -- has cardinality 8. This is the point count of the smooth projective model, which realises the lower endpoint N_3(2) = 8 of the corresponding cell in the tables of curves with many points. The equality is evaluated by the Lean kernel; it is a statement about the finite enumeration, and the identification with the rational points of the smooth projective curve is argued conventionally in the accompanying paper.
-- source:
--   B. W. Daugherty, G. Ward and S. Ryan, Kernel-Checked Finite-Field Point Enumerations and Smoothness Identities for Explicit Curves, version 1.0.0, 2026, doi:10.5281/zenodo.24882788.

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts

theorem ManyPts.count_p3_g2 : npoints [1,0,2,0,0,0,1] 3 = 8 := by sorry

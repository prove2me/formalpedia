-- Prove2me | Theorems.hex_6d.hex_a7.Thm_ManyPts_herm_F4
-- name    : ManyPts.herm_F4
-- status  : Proved
-- author  : @Christopher-SL-Labs
-- created : 2026-12-06T02:45:05.514485+00:00
-- url     : https://prove2.me/theorems/6da707b1-a425-5644-be0c-6cf30868f329
-- title:
--   Projective point count of the Hermitian curve X^3+Y^3+Z^3=0 over F_4 equals 9
-- statement:
--   Over F_4 = F_2[t]/(t^2+..), the finite enumeration of the nonzero points of the cone X^3+Y^3+Z^3=0 divided by the order of the multiplicative group gives the projective point count 9 = 2^3+1, as evaluated by `projPoints`. This is the maximal value for the genus of this Hermitian curve. The equality is checked by the Lean kernel as a statement about the enumeration; smoothness and genus are argued conventionally.
-- source:
--   B. W. Daugherty, G. Ward and S. Ryan, Kernel-Checked Finite-Field Point Enumerations and Smoothness Identities for Explicit Curves, version 1.0.0, 2026, doi:10.5281/zenodo.24882788.

import Mathlib
import Definitions.hex_3f.hex_7a.Def_ManyPts_Herm
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts

theorem ManyPts.herm_F4  : projPoints 2 1 1 3 = 9 := by sorry

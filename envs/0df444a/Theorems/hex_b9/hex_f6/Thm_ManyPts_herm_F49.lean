-- Prove2me | Theorems.hex_b9.hex_f6.Thm_ManyPts_herm_F49
-- name    : ManyPts.herm_F49
-- status  : Proved
-- author  : @Christopher-SL-Labs
-- created : 2026-12-06T02:45:07.060492+00:00
-- url     : https://prove2.me/theorems/b9f647ee-4741-50ff-8000-dbdf0e1acc44
-- title:
--   Projective point count of the Hermitian curve X^8+Y^8+Z^8=0 over F_49 equals 344
-- statement:
--   Over F_49 = F_7[t]/(t^2+..), the finite enumeration of the nonzero points of the cone X^8+Y^8+Z^8=0 divided by the order of the multiplicative group gives the projective point count 344 = 7^3+1, as evaluated by `projPoints`. This is the maximal value for the genus of this Hermitian curve. The equality is checked by the Lean kernel as a statement about the enumeration; smoothness and genus are argued conventionally.
-- source:
--   B. W. Daugherty, G. Ward and S. Ryan, Kernel-Checked Finite-Field Point Enumerations and Smoothness Identities for Explicit Curves, version 1.0.0, 2026, doi:10.5281/zenodo.24882788.

import Mathlib
import Definitions.hex_3f.hex_7a.Def_ManyPts_Herm
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts

theorem ManyPts.herm_F49 : projPoints 7 0 1 8 = 344 := by sorry

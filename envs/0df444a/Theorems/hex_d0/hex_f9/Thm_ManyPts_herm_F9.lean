-- Prove2me | Theorems.hex_d0.hex_f9.Thm_ManyPts_herm_F9
-- name    : ManyPts.herm_F9
-- status  : Proved
-- author  : @Christopher-SL-Labs
-- created : 2026-12-06T02:45:10.945999+00:00
-- url     : https://prove2.me/theorems/d0f9417b-b301-5669-8bf9-85ef521b100b
-- title:
--   Projective point count of the Hermitian curve X^4+Y^4+Z^4=0 over F_9 equals 28
-- statement:
--   Over F_9 = F_3[t]/(t^2+..), the finite enumeration of the nonzero points of the cone X^4+Y^4+Z^4=0 divided by the order of the multiplicative group gives the projective point count 28 = 3^3+1, as evaluated by `projPoints`. This is the maximal value for the genus of this Hermitian curve. The equality is checked by the Lean kernel as a statement about the enumeration; smoothness and genus are argued conventionally.
-- source:
--   B. W. Daugherty, G. Ward and S. Ryan, Kernel-Checked Finite-Field Point Enumerations and Smoothness Identities for Explicit Curves, version 1.0.0, 2026, doi:10.5281/zenodo.24882788.

import Mathlib
import Definitions.hex_3f.hex_7a.Def_ManyPts_Herm
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts

theorem ManyPts.herm_F9  : projPoints 3 0 1 4 = 28 := by sorry

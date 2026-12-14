-- Prove2me | Theorems.hex_50.hex_67.Thm_Romaniv2026ClearRings_bezout_edd_iff_nontrivially_clear
-- name    : Romaniv2026ClearRings.bezout_edd_iff_nontrivially_clear
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:32:03.530641+00:00
-- url     : https://prove2.me/theorems/5067d572-68da-53cb-8e72-03be42a679b5
-- title:
--   Theorem 3.1: elementary divisor domains via non-trivially clear 2 x 2 matrices
-- statement:
--   A commutative Bezout domain is an elementary divisor domain if and only if every full non-singular 2 x 2 matrix over it is non-trivially clear (without the hypothesis J(R) = 0).
-- source:
--   O. Romaniv, Clear Rings, Unit-Regular Stable Range One, and Peirce-Schur Decompositions, arXiv:2612.09557v1 (2026), Section 3, Theorem thm:bezout-no-J

import Definitions.hex_e2.hex_3d.Def_Romaniv2026ClearRings_Defs
import Mathlib

namespace Romaniv2026ClearRings

open Matrix

theorem bezout_edd_iff_nontrivially_clear (R : Type) [CommRing R] [IsDomain R] [IsBezout R] :
    IsElementaryDivisorDomain R ↔
      ∀ A : Matrix (Fin 2) (Fin 2) R, IsFull A → A.det ≠ 0 → IsNontriviallyClear A := by sorry

end Romaniv2026ClearRings

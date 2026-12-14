-- Prove2me | Theorems.hex_5a.hex_e3.Thm_Romaniv2026ClearRings_nontrivially_clear_iff_full
-- name    : Romaniv2026ClearRings.nontrivially_clear_iff_full
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:32:58.85896+00:00
-- url     : https://prove2.me/theorems/5ae3506d-404b-52ad-b3ca-a8c00b95e502
-- title:
--   Theorem 3.5: non-trivially clear n x n matrices are exactly the full ones
-- statement:
--   Over a commutative elementary divisor domain and for n >= 2, an n x n matrix is non-trivially clear if and only if it is full.
-- source:
--   O. Romaniv, Clear Rings, Unit-Regular Stable Range One, and Peirce-Schur Decompositions, arXiv:2612.09557v1 (2026), Section 3, Theorem thm:nxn-nontrivial

import Definitions.hex_e2.hex_3d.Def_Romaniv2026ClearRings_Defs
import Mathlib

namespace Romaniv2026ClearRings

open Matrix

theorem nontrivially_clear_iff_full (R : Type) [CommRing R] [IsDomain R]
    (hR : IsElementaryDivisorDomain R) (n : ℕ) (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) R) :
    IsNontriviallyClear A ↔ IsFull A := by sorry

end Romaniv2026ClearRings

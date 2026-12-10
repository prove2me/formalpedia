-- Prove2me | Theorems.hex_75.hex_79.Thm_Romaniv2026ClearRings_diag_three_isNontriviallyClear
-- name    : Romaniv2026ClearRings.diag_three_isNontriviallyClear
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:38:05.096543+00:00
-- url     : https://prove2.me/theorems/7579b3c0-57ab-5dd3-b07c-fb2667b6b083
-- title:
--   Theorem 3.5: the 3 x 3 block diag(1, d_2, d_3) is non-trivially clear
-- statement:
--   Over any nonzero commutative ring, diag(1, d_2, d_3) is non-trivially clear, via the paper's explicit R_{0,1} and U_1.
-- source:
--   O. Romaniv, Clear Rings, Unit-Regular Stable Range One, and Peirce-Schur Decompositions, arXiv:2612.09557v1 (2026), Section 3, proof of Theorem thm:nxn-nontrivial

import Definitions.hex_e2.hex_3d.Def_Romaniv2026ClearRings_Defs
import Mathlib

namespace Romaniv2026ClearRings

open Matrix

theorem diag_three_isNontriviallyClear {R : Type} [CommRing R] [Nontrivial R] (d₂ d₃ : R) :
    IsNontriviallyClear (!![1, 0, 0; 0, d₂, 0; 0, 0, d₃] : Matrix (Fin 3) (Fin 3) R) := by sorry

end Romaniv2026ClearRings

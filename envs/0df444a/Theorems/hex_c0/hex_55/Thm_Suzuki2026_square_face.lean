-- Prove2me | Theorems.hex_c0.hex_55.Thm_Suzuki2026_square_face
-- name    : Suzuki2026.square_face
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T20:00:09.518225+00:00
-- url     : https://prove2.me/theorems/c0555a8a-f762-50fd-b120-b0eb077ee9cf
-- title:
--   Square-face sign rule for the edge signs $\eta_i$
-- statement:
--   For $i\ne j$ and every $x$: $\eta_i(x)\eta_j(x\oplus e_i)=-\eta_j(x)\eta_i(x\oplus e_j)$.
-- source:
--   T. Suzuki, Exact Rigidity of Optimal (n,n-1) Quantum Random Access Codes, arXiv:2612.05055v1 (2026), Section 2.3, square cancellation

import Definitions.hex_bb.hex_21.Def_Suzuki2026_Defs
import Mathlib

namespace Suzuki2026

open Matrix

theorem square_face {n : ℕ} {i j : Fin n} (hij : i ≠ j) (x : Bits n) :
    eta i x * eta j (flip x i) = -(eta j x * eta i (flip x j)) := by sorry

end Suzuki2026

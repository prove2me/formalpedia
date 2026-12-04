-- Prove2me | Theorems.hex_c5.hex_bf.Thm_LefebvreLemmas_alg_circulant_three_det
-- name    : LefebvreLemmas.alg_circulant_three_det
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:04.787503+00:00
-- url     : https://prove2.me/theorems/c5bfe5bc-0375-5507-a8e2-07ee5cd87826
-- title:
--   Circulant three det
-- statement:
--   For $a, b, c$ in a commutative ring, the $3 \times 3$ circulant determinant factors as
--   $\det\begin{pmatrix} a & b & c \\ c & a & b \\ b & c & a \end{pmatrix} = a^3 + b^3 + c^3 - 3abc
--   = (a+b+c)(a^2+b^2+c^2-ab-bc-ca)$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Folklore (classical circulant determinant identity).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_circulant_three_det {R : Type*} [CommRing R] (a b c : R) :
    (!![a, b, c; c, a, b; b, c, a]).det
      = (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2 - a * b - b * c - c * a) := by sorry
end LefebvreLemmas

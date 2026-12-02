-- Prove2me | Theorems.hex_83.hex_43.Thm_Miyadera2026_D_via_H
-- name    : Miyadera2026.D_via_H
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T15:59:31.719412+00:00
-- url     : https://prove2.me/theorems/83430f67-842b-549e-944d-95badd1bf839
-- title:
--   Theorem 6.2: one Laurent polynomial for every teacher
-- statement:
--   If $h$ is the coefficient function of $H_i$, then for every weight $w$: $D^w_i(n)=\sum_{k=0}^{n}h_k\big(w(k+1)-w(k-1)\big)$ (with $w(k-1)$ read as $0$ for $k<2$); $D_i(n)=h_0$ for odd $n$ and $h_1$ for even $n$; and $W_i(n)=2\sum_{|k|\le n}h_k$.
-- source:
--   R. Miyadera, A habit of a teacher: an exact formula for a weighted version and a computer-assisted proof of the original puzzle, arXiv:2612.00079v1 (2026), Theorem 6.2

import Definitions.hex_12.hex_50.Def_Miyadera2026_Defs
import Mathlib

namespace Miyadera2026
open Finset Matrix

theorem D_via_H (n : ℕ) (i : Fin n) (h : ℤ → ℤ) (hh : IsH n i h) :
    (∀ w : ℕ → ℝ, Dw w n i = ∑ k ∈ range (n + 1), (h k : ℝ) *
      (w (k + 1) - if 2 ≤ k then w (k - 1) else 0)) ∧
    D n i = h (if n % 2 = 0 then 1 else 0) ∧
    W n i = 2 * ∑ k ∈ Icc (-(n : ℤ)) n, h k := by sorry

end Miyadera2026

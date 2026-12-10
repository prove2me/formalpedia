-- Prove2me | Theorems.hex_64.hex_b8.Thm_BassanSimonSkermanSpiro2026_modified_params
-- name    : BassanSimonSkermanSpiro2026.modified_params
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:42:56.639847+00:00
-- url     : https://prove2.me/theorems/64b885cd-9d56-5305-9d0e-28ac2b74fdc5
-- title:
--   Appendix A: parameters for modified conductance p/q <= 1/2
-- statement:
--   For p/q <= 1/2 the choice k = q - p + 1, l = p satisfies l <= k, k >= 2 and l/(k - 1 + l) = p/q.
-- source:
--   M. Bassan, D. G. Simon, F. Skerman and S. Spiro, What are the Possible Values of the Conductance of a Graph?, arXiv:2612.13221v1 (2026), Appendix A, proof of Proposition 1.3 (i)

import Definitions.hex_37.hex_27.Def_BassanSimonSkermanSpiro2026_Defs
import Mathlib

namespace BassanSimonSkermanSpiro2026

theorem modified_params (p q : ℕ) (hq : 1 ≤ q) (h : 2 * p ≤ q) :
    p ≤ q - p + 1 ∧ 2 ≤ q - p + 1 ∧
      ((p : ℚ) / ((q - p + 1 : ℕ) - 1 + p : ℚ)) = (p : ℚ) / q := by sorry

end BassanSimonSkermanSpiro2026

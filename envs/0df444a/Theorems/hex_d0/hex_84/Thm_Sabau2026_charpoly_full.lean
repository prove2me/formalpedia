-- Prove2me | Theorems.hex_d0.hex_84.Thm_Sabau2026_charpoly_full
-- name    : Sabau2026.charpoly_full
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T07:20:30.713397+00:00
-- url     : https://prove2.me/theorems/d084d2c1-9ea6-5b73-a2bb-eca047ab4f6f
-- title:
--   Table 1: characteristic polynomial of $-I+W$
-- statement:
--   The characteristic polynomial of $-I+W$ is $s^3+\tfrac{34}{5}s^2+\tfrac{7489}{400}s+\tfrac{456371}{4000}$.
-- source:
--   S. Sabau, A counterexample to a conjecture on the global exponential stability of linear-threshold networks, arXiv:2612.10134v1 (2026), Table 1, row $\{1,2,3\}$

import Definitions.hex_71.hex_b4.Def_Sabau2026_Defs
import Mathlib

namespace Sabau2026

theorem charpoly_full : (-1 + W0).charpoly =
    Polynomial.X ^ 3 + Polynomial.C (34 / 5 : ℝ) * Polynomial.X ^ 2 +
      Polynomial.C (7489 / 400) * Polynomial.X + Polynomial.C (456371 / 4000) := by sorry

end Sabau2026

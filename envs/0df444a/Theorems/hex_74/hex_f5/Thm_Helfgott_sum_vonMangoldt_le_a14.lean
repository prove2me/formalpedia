-- Prove2me | Theorems.hex_74.hex_f5.Thm_Helfgott_sum_vonMangoldt_le_a14
-- name    : Helfgott.sum_vonMangoldt_le_a14
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-11T12:38:21.122665+00:00
-- url     : https://prove2.me/theorems/74f5bf2c-3051-5443-bc6f-8f7253367cae
-- title:
--   [H,(2.14)] psi(y) <= 1.0004 y for y >= 2.5e7
-- statement:
--   ## Helfgott (2.14): $\psi(y) \le 1.0004\,y$ for $y\ge 2.5\cdot10^{7}$
--
--   For every real $y \ge 2.5\cdot 10^{7}$,
--   $$\sum_{n\le y}\Lambda(n)\ \le\ 1.0004\, y,$$
--   where $\Lambda$ is the von Mangoldt function.
--
--   This is [H, (2.14)]. In the repository it is obtained from Platt's GRH verification through Helfgott's `RSBounds` package (the kernel-checked PsiCert bound $|\psi(x)-x|\le 0.8\sqrt{x}$ on $[1500,10^{10}]$, plus Rosser-Schoenfeld 1975 above $e^{23}$). The minor arcs use it at $V\ge 2.7\cdot10^{7}$. Since `RSBounds` is not available here, it enters as a decomposition node.

import Mathlib

open Finset

namespace Helfgott

theorem sum_vonMangoldt_le_a14 (y : ℝ) (hy : 2.5e7 ≤ y) :
    ∑ n ∈ Icc 1 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) ≤ 1.0004 * y := by sorry

end Helfgott

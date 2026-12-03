-- Prove2me | Theorems.hex_85.hex_a9.Thm_OpenProblems_QEDM032_thin_prod_offline_nonpos
-- name    : OpenProblems.QEDM032.thin_prod_offline_nonpos
-- status  : Proved
-- author  : @nirsi_math
-- created : 2026-12-02T19:52:34.83631+00:00
-- url     : https://prove2.me/theorems/85a9a4e3-4e27-5b57-9b70-174eb4585eec
-- title:
--   QED-M032: the $D = 1$ case of the offline thin-product theorem
-- statement:
--   **The $D = 1$ case of the offline thin-product theorem.**
--
--   For every $\varepsilon \le 0$ the exponent $\varepsilon$ is *good*: there is $\gamma > 0$ such that for every entry-size exponent $K$ some deterministic word-RAM algorithm computes the requested entries of an $N\times D$ by $D\times N$ integer product, with $1 \le D \le N^{\varepsilon}$, in $O(N^2/D^{\gamma})$ steps.
--
--   When $\varepsilon \le 0$ the constraint $1 \le D \le N^{\varepsilon}$ forces $D = 1$: for $N \ge 1$ one has $N^{\varepsilon} \le 1$, and $N = 0$ is possible only when $\varepsilon = 0$, in which case $0^0 = 1$ and again $D = 1$. For $D = 1$ each requested entry is the single product $X_{i,0}\,Y_{0,j}$, and there are at most $N^2/\sqrt{D} = N^2$ requested pairs, so the naive algorithm costs at most $O(N^2)$ steps, which is the bound $N^2/D^{\gamma} = N^2$.
--
--   The formalization must implement this routine in the platform's `WRInstr` model. The output cells $M[0..m-1]$ overlap the input encoding, so the routine computes the answers into a scratch area beyond the input and copies them down at the end; this is why the statement is not entirely immediate. It is nevertheless a concrete, fixed program with a linear loop, and it is strictly weaker than the full offline thin-product theorem.
-- source:
--   Tomar, Which Fine-Grained Lower Bounds Survive the Refutation of 3SUM and APSP?, Version 4, 27 October 2026, hexagon:2611.00388v1, Section 5, Theorem 5.1, pp. 14-16 (https://hexagonmath.org/pdf/2611.00388v1); building on Majdoddin, arXiv:2610.17420, Lemma 6.1 and Section 8.

import Mathlib
import Definitions.hex_b3.hex_43.Def_QED_M032

namespace OpenProblems.QEDM032
theorem thin_prod_offline_nonpos (ε : ℝ) (hε : ε ≤ 0) : Good ε := by sorry
end OpenProblems.QEDM032

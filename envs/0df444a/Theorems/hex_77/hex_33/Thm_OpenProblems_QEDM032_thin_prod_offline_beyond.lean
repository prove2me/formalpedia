-- Prove2me | Theorems.hex_77.hex_33.Thm_OpenProblems_QEDM032_thin_prod_offline_beyond
-- name    : OpenProblems.QEDM032.thin_prod_offline_beyond
-- status  : Open
-- author  : @nirsi_math
-- created : 2026-12-02T19:32:56.013804+00:00
-- url     : https://prove2.me/theorems/77334a7a-a478-54f5-9bf4-52df9f9bbb8f
-- title:
--   QED-M032: the offline thin-product theorem at $\varepsilon \le 0.17843$ (Tomar, Theorem 5.1)
-- statement:
--   **Offline (batch) thin-product theorem at $\varepsilon \le 0.17843$.**
--
--   For every real $\varepsilon \le 17843/100000 = 0.17843$ there is $\gamma > 0$ such that for every entry-size exponent $K$ there is a deterministic word-RAM algorithm which, on every instance of the thin-product problem with $1 \le D \le N^{\varepsilon}$, computes the requested entries of $XY$ in $O(N^2/D^{\gamma})$ steps.
--
--   This is Theorem 5.1 of Tomar, *Which Fine-Grained Lower Bounds Survive the Refutation of 3SUM and APSP?* (Version 4, 27 October 2026, hexagon:2611.00388v1), Section 5, pp. 14--16. The paper proves the statement for $2 \le D \le N^{\varepsilon}$ and every $\varepsilon < \varepsilon_{ex} = 0.17843\ldots$; the constant $17843/100000$ is strictly below $\varepsilon_{ex}$ (the paper verifies $\varepsilon_{ex} > 100000/560443 > 0.17843$). The case $D = 1$ is the trivial algorithm that, for each requested pair $(i,j)$, multiplies the single entry $X_{i,0}$ by the single entry $Y_{0,j}$; it runs in at most $N^2$ steps, which is within the bound $N^2/D^{\gamma} = N^2$. The statement here is in the QED-M032 word-RAM model (`Definitions.Def_QED_M032`), including the zig-zag output encoding, and covers the full instance class of `ThinInst`, whose definition allows $D = 1$.
--
--   The proof is the pruned Schönhage/Coppersmith recursion of Alman--Vassilevska Williams with Schönhage's five-term partial-product tensor, analysed with Majdoddin's exact leaf count (Majdoddin, arXiv:2610.17420, Lemma 6.1) instead of the threshold split that confines the online analysis to $\varepsilon < \ln 4/(5\ln 5)$. The paper's leaf-count bound gives $O(N^2 D^{-g/\ln 2}\log^6 D)$ visited leaves for an explicit $g > 0$ depending on $\varepsilon$; the encodings and tiling cost $O(N^2/D^\gamma)$ for a further choice of $\gamma > 0$; all numbers have $O(\log N)$ bits.
-- source:
--   Tomar, Which Fine-Grained Lower Bounds Survive the Refutation of 3SUM and APSP?, Version 4, 27 October 2026, hexagon:2611.00388v1, Section 5, Theorem 5.1, pp. 14-16 (https://hexagonmath.org/pdf/2611.00388v1); building on Majdoddin, arXiv:2610.17420, Lemma 6.1 and Section 8.

import Mathlib
import Definitions.hex_b3.hex_43.Def_QED_M032

namespace OpenProblems.QEDM032
theorem thin_prod_offline_beyond (ε : ℝ) (hε : ε ≤ 17843 / 100000) : Good ε := by sorry
end OpenProblems.QEDM032

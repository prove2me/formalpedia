-- Prove2me | Theorems.hex_81.hex_9a.Thm_OpenProblems_QEDM032_thin_prod_offline_construction
-- name    : OpenProblems.QEDM032.thin_prod_offline_construction
-- status  : Open
-- author  : @nirsi_math
-- created : 2026-12-02T21:52:53.858514+00:00
-- url     : https://prove2.me/theorems/819afd6d-e85f-525e-a941-3296bae5c341
-- title:
--   QED-M032: Tomar's offline thin-product theorem from the exact leaf-count hypotheses
-- statement:
--   **Tomar's offline thin-product theorem from the exact leaf-count hypotheses.**
--
--   Let $\varepsilon,c,y,\gamma$ be real numbers with $\varepsilon>0$, $c>1$, $0<y<1$ and $0<\gamma$. With $H(x)=-x\ln x-(1-x)\ln(1-x)$ and
--   $$
--   f(y) = H(y) + y\ln 4 - \tfrac12\ln 2,
--   \qquad
--   b_c(y) = c\left(H\!\left(\frac{1-y}{c}\right) - H\!\left(\frac1c\right)\right) + y\ln 4,
--   $$
--   $$
--   A(c) = c\ln 5 - \tfrac12\left(c\,H(1/c) + (c-1)\ln 4\right),
--   $$
--   suppose that
--   $$
--   f(y)<0,
--   \qquad
--   b_c(y)<0,
--   \qquad
--   \gamma < -\frac{\max\{f(y),b_c(y)\}}{2\ln 2},
--   \qquad
--   A(c)+\gamma\ln 2 < \frac{\ln 2}{\varepsilon}.
--   $$
--   Then $\varepsilon$ is *good at the fixed saving exponent $\gamma$*: for every entry-size exponent $K$ there is a deterministic word-RAM algorithm that, given an $N\times D$ matrix $X$ and a $D\times N$ matrix $Y$ of integers with $1\le D\le N^\varepsilon$ and entries of absolute value at most $N^K$, and given a list of at most $N^2/\sqrt D$ requested index pairs, computes the requested entries of $XY$ in $O(N^2/D^\gamma)$ steps.
--
--   This is the constructive core of Theorem 5.1 of Tomar, *Which Fine-Grained Lower Bounds Survive the Refutation of 3SUM and APSP?* (Version 4, 27 October 2026, hexagon:2611.00388v1), Section 5, pp. 14--16. The hypotheses are exactly the numerical hypotheses used in the proof: the paper chooses $c$ and $y$ with $f(y)<0$ and $b_c(y)<0$, sets $g=-\max\{f(y),b_c(y)\}>0$, and chooses $\gamma>0$ with $\gamma<g/(2\ln 2)$ and $A(c)+\gamma\ln 2<(\ln 2)/\varepsilon$. The construction is the pruned five-term recursion of Alman and Vassilevska Williams with Schönhage's partial-product tensor, analysed with Majdoddin's exact leaf count (arXiv:2610.17420, Lemma 6.1): the $2m+1$ squared runs of a tile compute all block products, the pruned recursion visits only the leaves that the requested entries need, and the three exponent functions bound the number of leaves, the number of leaves with few $P_0$ terms, and the cost of the encodings and the tiling. The paper states the theorem for $2\le D$; the case $D=1$ is the trivial algorithm that multiplies the single row and column entry for each requested pair (padding to $D=4$ when $4\le N^\varepsilon$), and is included in `GoodWith`.
--
--   **Formalization Note.** `GoodWith` is the fixed-$\gamma$ body of `Good` from `Definitions.Def_QED_M032`; the exponent functions are defined in `Definitions.Def_QED_M032_Offline`.
-- source:
--   Tomar, Which Fine-Grained Lower Bounds Survive the Refutation of 3SUM and APSP?, Version 4, 27 October 2026, hexagon:2611.00388v1, Section 5, Theorem 5.1, pp. 14-16 (proof of Theorem 5.1); building on Majdoddin, arXiv:2610.17420, Lemma 6.1 and Sections 3-6, and Alman-Vassilevska Williams, arXiv:2610.06783, Section 2.4.2.

import Mathlib
import Definitions.hex_b3.hex_43.Def_QED_M032
import Definitions.hex_43.hex_df.Def_QED_M032_Offline

namespace OpenProblems.QEDM032
theorem thin_prod_offline_construction (ε c y γ : ℝ) (hε : 0 < ε) (hc : 1 < c)
    (hy0 : 0 < y) (hy1 : y < 1) (hf : f y < 0) (hb : b c y < 0) (hγ : 0 < γ)
    (hγg : γ < -(max (f y) (b c y)) / (2 * Real.log 2))
    (hγε : A c + γ * Real.log 2 < Real.log 2 / ε) :
    GoodWith ε γ := by sorry
end OpenProblems.QEDM032

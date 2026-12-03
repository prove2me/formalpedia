-- Prove2me | Theorems.hex_b0.hex_19.Thm_OpenProblems_QEDM032_thin_prod_offline_leaf_analysis
-- name    : OpenProblems.QEDM032.thin_prod_offline_leaf_analysis
-- status  : Proved
-- author  : @nirsi_math
-- created : 2026-12-02T22:22:17.528382+00:00
-- url     : https://prove2.me/theorems/b019b669-5af3-5831-bc6c-fc8905247ef7
-- title:
--   QED-M032: the leaf-count bound for the pruned five-term recursion
-- statement:
--   **The leaf-count bound for the pruned five-term recursion.**
--
--   Under the hypotheses of `thin_prod_offline_construction`, there is a constant $C\ge 0$ such that for every thin-product instance,
--   $$
--   L^2\,(2m+1)(m+1)(L+1)^2\,N^2\,e^{-2mg}
--   \;\le\; C\left(\frac{N^2}{D^\gamma}+1\right),
--   $$
--   where $m$ is the level of the padded inner dimension $4^{m-1}<D\le 4^m$, $L=\lceil cm\rceil$ and $g=-\max\{f(y),b_c(y)\}>0$.
--
--   This is the numerical part of the leaf analysis of Tomar, Section 5, paragraph "Leaves". Majdoddin's exact leaf count (arXiv:2610.17420, Lemma 6.1) gives, for every set $U$ of read output strings,
--   $$
--   |\mathrm{Leaves}(U)|\le \sum_{d=0}^{2m}\min\{|U|\alpha'_d,\ \beta'_d\},
--   \qquad
--   \alpha'_d=\binom{2m}{d}4^d,
--   $$
--   where $\beta'_d$ is the convolution of the half-counts $\beta_e=\binom{L}{m-e}4^{L-m+e}$. Summing over the tiles, using $|W|\le 2^{1-m}N^2$ and $E\ge \mu_\infty^4 K^2N_0^2$, and applying the entropy bounds for $f$ and $b_c$ gives
--   $$
--   \sum_{T}|\mathrm{Leaves}(W_T)|\le 4\mu_\infty^{-4}(2m+1)(m+1)(L+1)^2N^2e^{-2mg}.
--   $$
--   Multiplying by the $O(L^2)$ operations per visited leaf gives the left-hand side. Since $e^{2m}=D_{\mathrm{pad}}^{1/\ln 2}$ and $D_{\mathrm{pad}}\le 4D$, and since $\gamma<g/(2\ln 2)$, the exponential factor is at most $D^{-2\gamma}$; the polynomial factor $L^2(2m+1)(m+1)(L+1)^2$ is absorbed into $D^\gamma$ up to a constant.
--
--   **Formalization Note.** The exact combinatorial leaf count is part of the algorithm child; this child isolates the analytic inequality that converts it into $N^2/D^\gamma$.
-- source:
--   Tomar, Which Fine-Grained Lower Bounds Survive the Refutation of 3SUM and APSP?, Version 4, 27 October 2026, hexagon:2611.00388v1, Section 5, proof of Theorem 5.1, pp. 14-16; building on Majdoddin, arXiv:2610.17420, Sections 3-6 and Lemma 6.1, and Alman-Vassilevska Williams, arXiv:2610.06783, Section 2.4.2 and Lemma 10.

import Mathlib
import Definitions.hex_b3.hex_43.Def_QED_M032
import Definitions.hex_43.hex_df.Def_QED_M032_Offline
import Definitions.hex_a4.hex_9f.Def_QED_M032_OfflineConstruction

namespace OpenProblems.QEDM032
theorem thin_prod_offline_leaf_analysis (ε c y γ : ℝ) (hε : 0 < ε) (hc : 1 < c)
    (hy0 : 0 < y) (hy1 : y < 1) (hf : f y < 0) (hb : b c y < 0) (hγ : 0 < γ)
    (hγg : γ < -(max (f y) (b c y)) / (2 * Real.log 2))
    (hγε : A c + γ * Real.log 2 < Real.log 2 / ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : ℕ) (x : ThinInst ε K),
      leafOps c y x.N x.D ≤ C * ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γ + 1) := by sorry
end OpenProblems.QEDM032

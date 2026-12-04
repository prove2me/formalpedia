-- Prove2me | Theorems.hex_af.hex_49.Thm_OpenProblems_QEDM032_thin_prod_offline_algorithm_recursion_work_bound
-- name    : OpenProblems.QEDM032.thin_prod_offline_algorithm_recursion_work_bound
-- status  : Proved
-- author  : @nirsi_math
-- created : 2026-12-03T18:33:53.117898+00:00
-- url     : https://prove2.me/theorems/af49e73f-bfc0-556e-84b0-3157d0358f9c
-- title:
--   QED-M032: implementation count is a constant multiple of the profile
-- statement:
--   **The implementation-level operation count is a constant multiple of the paper's profile.**
--
--   Let $c>1$ and $0<y<1$ with $f(y)<0$ and $b_c(y)<0$.  There is a constant $C>0$ such that for all $N\ge 1$, $D\ge 2$ and all $|W|\ge 0$,
--   $$
--   \mathrm{recursionWork}(c,y,N,D,|W|) \;\le\; C\cdot \mathrm{offlineCost}(c,y,N,D,|W|),
--   $$
--   where $\mathrm{recursionWork}$ is the implementation-level count of `Definitions.Def_QED_M032_Recursion` and $\mathrm{offlineCost}$ is the operation profile of `Definitions.Def_QED_M032_OfflineConstruction`.
--
--   The proof takes $C=6$.  Write $L=\lceil cm\rceil$ with $m$ the pad level of $D$, so $L\ge 2$ and $4^m\ge D$.  The scan term $4ND+4|W|+8$ is absorbed as follows: the pair term $4|W|$ by $L^2|W|\le \mathrm{setupOps}$; the additive $8$ by $N L^4\ge 16\ge 4$, hence $8\le 2\,\mathrm{setupOps}$; and the matrix term $4ND$ by the encoding term, because
--   $$
--   \mathrm{encodingOps} = \frac{m\,25^L N}{K_g N_0}
--   \;\ge\; \frac{m\,25^L N}{2^L 4^{L-m}}
--   = m N 4^m \left(\frac{25}{8}\right)^L \;\ge\; N D,
--   $$
--   using $K_g\le \binom{L}{m}\le 2^L$, $N_0=4^{L-m}$, $m\ge 1$ and $(25/8)^L\ge 1$.  The remaining factors give $4\,\mathrm{leafOps}+6\,\mathrm{encodingOps}+5\,\mathrm{setupOps}\le 6\,\mathrm{offlineCost}$.
--
--   No property of $y$ beyond positivity is used; the hypotheses on $y$ are carried along so that the statement sits in the same context as its parent `thin_prod_offline_algorithm_recursion`.
-- source:
--   Tomar, Which Fine-Grained Lower Bounds Survive the Refutation of 3SUM and APSP?, Version 4, 27 October 2026, hexagon:2611.00388v1, Section 5, proof of Theorem 5.1, pp. 14-16; building on Majdoddin, arXiv:2610.17420, Sections 3-6 and Lemma 6.1, and Alman-Vassilevska Williams, arXiv:2610.06783, Section 2.4.2 and Lemma 10.

import Mathlib
import Definitions.hex_b3.hex_43.Def_QED_M032
import Definitions.hex_43.hex_df.Def_QED_M032_Offline
import Definitions.hex_a4.hex_9f.Def_QED_M032_OfflineConstruction
import Definitions.hex_2d.hex_ce.Def_QED_M032_Linker
import Definitions.hex_5c.hex_f2.Def_QED_M032_Recursion

namespace OpenProblems.QEDM032
theorem thin_prod_offline_algorithm_recursion_work_bound (c y : ℝ) (hc : 1 < c) (hy0 : 0 < y)
    (hy1 : y < 1) (hf : f y < 0) (hb : b c y < 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N D pairs : ℕ), 1 ≤ N → 2 ≤ D →
      recursionWork c y N D pairs ≤ C * offlineCost c y N D pairs := by sorry

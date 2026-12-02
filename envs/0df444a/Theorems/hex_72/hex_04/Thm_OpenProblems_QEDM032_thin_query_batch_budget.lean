-- Prove2me | Theorems.hex_72.hex_04.Thm_OpenProblems_QEDM032_thin_query_batch_budget
-- name    : OpenProblems.QEDM032.thin_query_batch_budget
-- status  : Proved
-- author  : @nirsi_math
-- created : 2026-12-01T23:26:47.352305+00:00
-- url     : https://prove2.me/theorems/7204359f-dd86-5b6a-aa11-7a69e44d0e22
-- title:
--   QED-M032: budget comparison for the data-structure-to-batch passage
-- statement:
--   This is the real-arithmetic budget comparison used in the passage from the data-structure form to the prescribed-entries form of the thin-product matrix theorem.
--
--   Let $\varepsilon < 1/2$, $\gamma_p > 0$ and $0 < \gamma_q < 1/2$. Put
--   $$\gamma = \min\left(\gamma_p,\ \tfrac12 - \gamma_q\right) > 0.$$
--   For all natural numbers $N, D, m$ with $1 \le D$, $D \le N^\varepsilon$ and
--   $$m \le \frac{N^2}{\sqrt D},$$
--   the following bound holds:
--   $$\frac{N^2}{D^{\gamma_p}} + m\,D^{\gamma_q} + \bigl(3 + 2ND + 2m\bigr) + m + 1 \;\le\; C\left(\frac{N^2}{D^{\gamma}} + 1\right)$$
--   for a constant $C > 0$ independent of $N, D, m$.
--
--   The four terms on the left are respectively the preprocessing budget, the total query budget for $m$ requested entries, the length of the input encoding, and the number of pairs; the right-hand side is the prescribed-entries budget $N^2/D^\gamma$. The inequality records that each of these terms is dominated by $N^2/D^\gamma$: $D \le N^\varepsilon$ with $\varepsilon < 1/2$ gives $ND \le N^2/D^\gamma$, and $m \le N^2/\sqrt D$ gives $m\,D^{\gamma_q} \le N^2/D^{1/2-\gamma_q} \le N^2/D^\gamma$.
--
--   **Formalization Note** The input encoding length of a thin-product instance is $3 + 2ND + 2m$, where $m$ is the number of requested pairs. Real powers are `Real.rpow`; `Real.sqrt D` is written separately because the hypothesis on $m$ is stated with the square root.
-- source:
--   Majdoddin, Thin matrix products up to D <= N^0.172 and lossless reductions for 3SUM, Exact Triangle and APSP, arXiv:2610.17420, Theorems 24 and 25 (the prescribed-entries budget N^2/D^gamma with gamma = min(gamma_p, 1/2 - gamma_q)); the encoding length is Definition ThinInst.enc in the QED-M032 statement.

import Mathlib
import Definitions.hex_5a.hex_ac.Def_QED_M032_DS

namespace OpenProblems.QEDM032

theorem thin_query_batch_budget
    (ε γp γq : ℝ) (hε : ε < 1 / 2) (hγp : 0 < γp) (hγq : 0 < γq) (hγq' : γq < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N D m : ℕ), 1 ≤ D → (D : ℝ) ≤ (N : ℝ) ^ ε →
      (m : ℝ) ≤ (N : ℝ) ^ 2 / Real.sqrt D →
      ((N : ℝ) ^ 2 / (D : ℝ) ^ γp + (m : ℝ) * (D : ℝ) ^ γq
        + ((3 + 2 * N * D + 2 * m : ℕ) : ℝ) + (m : ℝ) + 1) ≤
        C * ((N : ℝ) ^ 2 / (D : ℝ) ^ (min γp (1 / 2 - γq)) + 1) := by sorry

end OpenProblems.QEDM032

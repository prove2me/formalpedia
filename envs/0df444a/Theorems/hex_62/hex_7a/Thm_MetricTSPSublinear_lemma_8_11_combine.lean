-- Prove2me | Theorems.hex_62.hex_7a.Thm_MetricTSPSublinear_lemma_8_11_combine
-- name    : MetricTSPSublinear.lemma_8_11_combine
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:57:32.973607+00:00
-- url     : https://prove2.me/theorems/627a2b1c-a77c-430a-8a77-77e39b7dbfda
-- title:
--   Lemma 8.11: $\sum(A_P-2\tau_P)\ge w_T(T\setminus H)-8D_U-A_H/\lambda-n\sigma$
-- statement:
--   The combination step in the proof of **Lemma 8.11** of Azarmehr–Behnezhad: "Subtracting twice the cover bound from the local-weight bound in Claims 8.13 and 8.14 gives
--   $$\sum_{P\text{ contracted}}(A_P-2\tau_P)\ge w_T(T\setminus H)-8D_U-\frac{A_H}{\lambda}-n\sigma.$$
--   Here, $A_H\le M$, $D_U\le M-w(T^*)+n\sigma$."
--
--   **Setting.** Write $A=\sum_PA_P$ and $\tau=\sum_P\tau_P$ over contracted cells, and $W=w_T(T\setminus H)$. Let $\lambda>0$. Assume
--
--   1. (Claim 8.13) $A\ \ge\ W+\bigl(1-\frac1\lambda\bigr)A_H-2D_U-n\sigma$;
--   2. (Claim 8.14) $\tau\ \le\ \frac{A_H}{2}+3D_U$;
--   3. $A_H\le M$ and $D_U\le M-w(T^*)+n\sigma$.
--
--   **Claim.**
--   $$A-2\tau\ \ge\ W-8D_U-\frac{A_H}{\lambda}-n\sigma,\qquad A-2\tau\ \ge\ W-8\bigl(M-w(T^*)\bigr)-\frac M\lambda-9n\sigma .$$
--
--   With $W\ge\sum_P(R_P-G_P)$ and Claim 8.12, the second bound gives Lemma 8.11, including its stronger form for $A_P-2\tau_P$.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 8.2, proof of Lemma 8.11 after Claim 8.14 (p.32)

import Mathlib

namespace MetricTSPSublinear

theorem lemma_8_11_combine (A tau W AH DU M wTstar lam nσ : ℝ) (hlam : 0 < lam)
    (h813 : W + (1 - 1 / lam) * AH - 2 * DU - nσ ≤ A)
    (h814 : tau ≤ AH / 2 + 3 * DU)
    (hAH : AH ≤ M) (hDU : DU ≤ M - wTstar + nσ) :
    W - 8 * DU - AH / lam - nσ ≤ A - 2 * tau ∧
    W - 8 * (M - wTstar) - M / lam - 9 * nσ ≤ A - 2 * tau := by sorry

end MetricTSPSublinear

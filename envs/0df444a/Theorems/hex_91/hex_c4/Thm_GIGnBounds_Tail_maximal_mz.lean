-- Prove2me | Theorems.hex_91.hex_c4.Thm_GIGnBounds_Tail_maximal_mz
-- name    : GIGnBounds.Tail.maximal_mz
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:18:29.155952+00:00
-- url     : https://prove2.me/theorems/91c47c90-3136-554f-88bc-49737c4137ad
-- title:
--   Maximal Marcinkiewicz–Zygmund inequality: $\mathbb E\max_{k\le n}|S_k|^r \le 4(8.6\sqrt r)^r n^{r/2}\mathbb E|X|^r$
-- statement:
--   **A maximal Marcinkiewicz–Zygmund inequality with explicit constant.**
--
--   Let $X_0, X_1, X_2, \dots$ be independent, identically distributed, integrable real random variables with $\mathbb E[X_0]=0$. Let $r\ge 2$ with $\mathbb E|X_0|^r<\infty$, and write $S_k=\sum_{j<k}X_j$ for the partial sums ($S_0=0$). Then for every $n\ge 0$,
--
--   $$
--   \mathbb E\Big[\max_{0\le k\le n}|S_k|^r\Big]\;\le\;4\,\big(8.6\,r^{1/2}\big)^r\,n^{r/2}\,\mathbb E|X_0|^r .
--   $$
--
--   This is the maximal form of the Marcinkiewicz–Zygmund inequality (Lemma 26 of Li–Goldberg): up to a constant, the running maximum of a centred random walk has the same $r$-th moment scaling $n^{r/2}$ as its endpoint. It is the probabilistic input for bounding central moments of renewal processes, where the number of renewals is controlled by the maximal deviation of the centred partial sums of the inter-renewal times (Lemma 20 / Corollary 13 of Li–Goldberg).
--
--   **Formalization Note** The maximum is `Finset.sup'` over `k ∈ {0,…,n}`. "Identically distributed" is stated as equality of push-forward laws with that of $X_0$, and integrability and mean zero are assumed for every index.
-- source:
--   Maximal version of Li–Goldberg, arXiv:1706.04628v3, Lemma 26 (p. 76; Ren–Liang, Statist. Probab. Lett. 53 (2001), Theorem 2), combined with Ottaviani's maximal inequality (e.g. Gut, Probability: A Graduate Course, 2nd ed., Springer 2013, Ch. 3, Theorem 7.7); used in place of the Burkholder–Rosenthal inequality (Lemma 21, p. 70) in the proof of Lemma 20 / Corollary 13.

import Mathlib

open MeasureTheory ProbabilityTheory

namespace GIGnBounds.Tail

theorem maximal_mz {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hid : ∀ i, P.map (X i) = P.map (X 0)) (hint : ∀ i, Integrable (X i) P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) (r : ℝ) (hr : 2 ≤ r)
    (hmom : ∫⁻ ω, ENNReal.ofReal (|X 0 ω| ^ r) ∂P < ⊤) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k => |∑ j ∈ Finset.range k, X j ω|)) ^ r) ∂P ≤
      ENNReal.ofReal (4 * (86 / 10 * r ^ ((1 : ℝ) / 2)) ^ r * (n : ℝ) ^ (r / 2)) *
        ∫⁻ ω, ENNReal.ofReal (|X 0 ω| ^ r) ∂P := by sorry

end GIGnBounds.Tail

-- Prove2me | Theorems.hex_b7.hex_c2.Thm_MetricTSPSublinear_shortening_restriction
-- name    : MetricTSPSublinear.shortening_restriction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:14:36.885112+00:00
-- url     : https://prove2.me/theorems/b7c26719-703f-4935-8f49-736ffbc3490b
-- title:
--   Lemmas 4.4, 5.2: restricting an MST shortening to subtrees
-- statement:
--   The "shortening" monotonicity step used twice in Azarmehr–Behnezhad.
--
--   1. Proof of **Lemma 4.4**: "take an MST shortening $T_0$ with $w(T_0)\ge M-2D$ … Therefore, we have $K(S)\ge w(T_0\langle S\rangle)\ge w(T\langle S\rangle)-2D$."
--   2. Proof of **Lemma 5.2**: "$w(T_0\langle S\cup N\rangle)-w(T_0\langle S\rangle)\le w(T\langle S\cup N\rangle)-w(T\langle S\rangle)$ … the first inequality follows from the fact that $T_0$ is a shortening of $T$."
--
--   **Setting.**
--
--   1. $E$ is the edge set of the MST $T$, with weights $w_T$. A shortening $T_0$ has weights $w_0(e)\le w_T(e)$ for every $e\in E$.
--   2. The total decrease satisfies $w(T)-w(T_0)=\sum_E(w_T-w_0)\le2D$, as in Lemma 4.3.
--   3. $H_1\subseteq H_2\subseteq E$ are edge sets, for example $H_1=T\langle S\rangle$ and $H_2=T\langle S\cup N\rangle$ (minimal subtrees have nested edge sets).
--
--   **Claim.**
--
--   1. $\displaystyle w_0(H_2)\ge w_T(H_2)-2D$ and $w_0(H_2)\le w_T(H_2)$.
--   2. $\displaystyle w_0(H_2)-w_0(H_1)\ \le\ w_T(H_2)-w_T(H_1)$.
--
--   Here $w(H)=\sum_{e\in H}w(e)$. Item 1 with $H_2=T\langle S\rangle$ is the middle step of Lemma 4.4. Item 2 is the first inequality in the proof of Lemma 5.2.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, proof of Lemma 4.4 (p.14) and proof of Lemma 5.2 (p.17)

import Mathlib

namespace MetricTSPSublinear

theorem shortening_restriction {ι : Type} [DecidableEq ι] (E H1 H2 : Finset ι) (h12 : H1 ⊆ H2) (h2E : H2 ⊆ E)
    (wT w0 : ι → ℝ) (hle : ∀ e ∈ E, w0 e ≤ wT e) (D : ℝ)
    (hD : ∑ e ∈ E, wT e - ∑ e ∈ E, w0 e ≤ 2 * D) :
    ∑ e ∈ H2, wT e - 2 * D ≤ ∑ e ∈ H2, w0 e ∧ ∑ e ∈ H2, w0 e ≤ ∑ e ∈ H2, wT e ∧
    ∑ e ∈ H2, w0 e - ∑ e ∈ H1, w0 e ≤ ∑ e ∈ H2, wT e - ∑ e ∈ H1, wT e := by sorry

end MetricTSPSublinear

-- Prove2me | Theorems.hex_4d.hex_4f.Thm_GIGnBounds_Tail_lemma_26
-- name    : GIGnBounds.Tail.lemma_26
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:41:15.809023+00:00
-- url     : https://prove2.me/theorems/4d4f2e56-e075-53d8-b029-07a97854d0d8
-- title:
--   Marcinkiewicz–Zygmund inequality: $\mathbb E|\sum_{i\le k} X_i|^r \le (4.3\sqrt r)^r\,\mathbb E|X_1|^r\,k^{r/2}$
-- statement:
--   This is the Marcinkiewicz–Zygmund inequality with an explicit constant (Ren–Liang), in the form used as Lemma 26 of Li–Goldberg.
--
--   Let $k\ge 1$ and let $X_1,\dots,X_k$ be independent, identically distributed, integrable real random variables with $\mathbb E[X_1]=0$. Let $r\ge 2$ and assume $\mathbb E[|X_1|^r]<\infty$. Then
--
--   $$
--   \mathbb E\Big[\Big|\sum_{i=1}^k X_i\Big|^r\Big]\;\le\;\big(4.3\,r^{1/2}\big)^r\,\mathbb E\big[|X_1|^r\big]\,k^{r/2}.
--   $$
--
--   The $k^{r/2}$ (central-limit) scaling is what turns bounds on moments of a single centered summand into bounds on moments of sums. Li–Goldberg apply it to $X_i=N_{e,i}(t)-t$ (proof of Lemma 5) and to block sums of such terms (proof of Lemma 6).
--
--   **Formalization Note** The variables are indexed by an arbitrary finite type $\iota$ with $k=|\iota|$. "Identically distributed" is stated as equality of all push-forward laws with that of a fixed index $i_0$. Moments are Lebesgue integrals in $[0,\infty]$.
-- source:
--   Li–Goldberg, Simple and explicit bounds for multi-server queues with 1/(1-ρ) scaling, arXiv:1706.04628v3, p. 76, Lemma 26 (citing Ren & Liang, On the best constant in Marcinkiewicz–Zygmund inequality, Statist. Probab. Lett. 53 (2001), Theorem 2)

import Mathlib

open MeasureTheory ProbabilityTheory

namespace GIGnBounds.Tail

theorem lemma_26 {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ι → Ω → ℝ) (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (i₀ : ι) (hid : ∀ i, P.map (X i) = P.map (X i₀)) (hint : Integrable (X i₀) P)
    (hmean : ∫ ω, X i₀ ω ∂P = 0) (r : ℝ) (hr : 2 ≤ r)
    (hmom : ∫⁻ ω, ENNReal.ofReal (|X i₀ ω| ^ r) ∂P < ⊤) :
    ∫⁻ ω, ENNReal.ofReal (|∑ i, X i ω| ^ r) ∂P ≤
      ENNReal.ofReal ((43 / 10 * r ^ ((1 : ℝ) / 2)) ^ r * (Fintype.card ι : ℝ) ^ (r / 2)) *
        ∫⁻ ω, ENNReal.ofReal (|X i₀ ω| ^ r) ∂P := by sorry

end GIGnBounds.Tail

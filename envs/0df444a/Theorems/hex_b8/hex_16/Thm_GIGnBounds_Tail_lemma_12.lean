-- Prove2me | Theorems.hex_b8.hex_16.Thm_GIGnBounds_Tail_lemma_12
-- name    : GIGnBounds.Tail.lemma_12
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:50:02.556243+00:00
-- url     : https://prove2.me/theorems/b816276b-7ef5-5776-b178-05c462e0187f
-- title:
--   Lemma 12 — maximal inequality for the centred pooled renewal process at integer times
-- statement:
--   Let $\{\mathcal N_{e,i},1\le i\le n\}$ be $n\ge1$ mutually independent equilibrium renewal processes whose renewal intervals are distributed as a nonnegative random variable $S$ with $\mathbb E[S]=1$, and let $N_{e,i}(t)$ be the number of renewals of $\mathcal N_{e,i}$ in $[0,t]$. Suppose that for some constants $C_1>0$, $s>1$ and $r_1\ge s$ the following condition holds:
--
--   (i) for all $t\ge1$,
--   $$\mathbb E\Big[\Big|\sum_{i=1}^nN_{e,i}(t)-nt\Big|^{r_1}\Big]\le C_1n^{r_1/2}t^{s}.$$
--
--   Then for all non-negative integers $k$ and all $x>0$,
--   $$\mathbb P\Big(\max_{j\in\{1,\dots,k\}}\Big|nj-\sum_{i=1}^nN_{e,i}(j)\Big|\ge x\Big)\le 2.25\times2^{s}\times\Big(\frac{2(r_1+1)}{s-1}\Big)^{r_1+1}C_1n^{r_1/2}k^{s}x^{-r_1}.$$
--
--   This is the integer-time maximal inequality for the centred pooled renewal process; it supplies condition (i) of Lemma 11 in the proof of Lemma 4.
--
--   **Formalization Note** The processes are given by a `ServiceFamily` (mutually independent renewal intervals with the prescribed laws), the moment in (i) is a lower Lebesgue integral of $|\cdot|^{r_1}$, the maximum is written as an existential over $j\in\{1,\dots,k\}$, and $\big(\frac{2(r_1+1)}{s-1}\big)^{r_1+1}$ is the paper's $\big(2\frac{r_1+1}{s-1}\big)^{r_1+1}$ from Lemma 18.
-- source:
--   Y. Li and D. A. Goldberg, Simple and explicit bounds for multi-server queues with 1/(1−ρ) scaling, arXiv:1706.04628v3, https://arxiv.org/abs/1706.04628v3, §7.2.2, p. 35, Lemma 12 (proof in supplemental appendix §8.11.2, p. 68)

import Mathlib
import Definitions.hex_d9.hex_7d.Def_GIGnBounds_Tail_Setting

open MeasureTheory ProbabilityTheory

namespace GIGnBounds.Tail

theorem lemma_12 (n : ℕ) (hn : 1 ≤ n) (μS : Measure ℝ) [IsProbabilityMeasure μS]
    (hS : IsTimeLaw μS) (hS1 : mean μS = 1)
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ServiceFamily Ω P n μS) (C₁ r₁ s : ℝ) (hC₁ : 0 < C₁) (hs : 1 < s) (hr₁s : s ≤ r₁)
    (hi : ∀ t : ℝ, 1 ≤ t →
      ∫⁻ ω, ENNReal.ofReal (|∑ i, (F.Ne i ω t : ℝ) - n * t| ^ r₁) ∂P ≤
        ENNReal.ofReal (C₁ * (n : ℝ) ^ (r₁ / 2) * t ^ s))
    (k : ℕ) (x : ℝ) (hx : 0 < x) :
    P.real {ω | ∃ j ∈ Finset.Icc 1 k, x ≤ |(n : ℝ) * j - ∑ i, (F.Ne i ω j : ℝ)|} ≤
      9 / 4 * 2 ^ s * (2 * (r₁ + 1) / (s - 1)) ^ (r₁ + 1) * C₁ * (n : ℝ) ^ (r₁ / 2) *
        (k : ℝ) ^ s * x ^ (-r₁) := by sorry

end GIGnBounds.Tail

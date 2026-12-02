-- Prove2me | Theorems.hex_48.hex_ce.Thm_GIGnBounds_Tail_eqCount_mgf_short
-- name    : GIGnBounds.Tail.eqCount_mgf_short
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:03:53.651091+00:00
-- url     : https://prove2.me/theorems/48ce83f9-645b-5753-b0d1-99101b00a308
-- title:
--   Sub-Gaussian mgf bound for $N_e(t)-t$, $t\le 1$
-- statement:
--   **Sub-Gaussian moment generating function bound for an equilibrium renewal count on a short interval.**
--
--   Let $S\ge 0$ be a random variable with law $\mu_S$, $\mathbb E[S]=1$ and $m_2:=\mathbb E[S^2]<\infty$. Let $R, S_0, S_1, \dots$ be independent, where $R$ has the equilibrium law $R(S)$ (density $z\mapsto\mathbb P(S>z)$ on $(0,\infty)$) and every $S_j$ has law $\mu_S$. Let
--   $$N_e(t)=\#\Big\{k\ge 0:\ R+\sum_{j<k}S_j\le t\Big\}$$
--   be the number of renewals in $[0,t]$ of the resulting equilibrium renewal process. Then for every $t\in(0,1]$ and every real $s$ with $|s|\le \frac{1}{16\,m_2}$,
--
--   $$
--   \mathbb E\Big[e^{\,s\,(N_e(t)-t)}\Big]\;\le\;\exp\big(1600\,m_2^2\,s^2\,t\big).
--   $$
--
--   Since $\mathbb E[N_e(t)]=t$, this says that on a short interval the centred count $N_e(t)-t$ is sub-Gaussian with variance proxy of order $m_2^2\,t$, for parameters $s$ up to order $1/m_2$. By independence the bound multiplies over servers. This yields the $(nt)^{r/2}$ scaling of the central moments of the pooled count $\sum_{i=1}^n N_{e,i}(t)$ for $t\in[2/n,1]$ (Lemma 6 of Li–Goldberg).
--
--   **Formalization Note** The renewal intervals are indexed by `Option ℕ`: `none` is the equilibrium first interval $R$ and `some j` is $S_j$. The count is `eqCount`, and $m_2$ is the Bochner integral $\int x^2\,d\mu_S$ (finite by hypothesis).
-- source:
--   Li–Goldberg, Simple and explicit bounds for multi-server queues with 1/(1-ρ) scaling, arXiv:1706.04628v3, §8.12–8.13: tail estimate (56) in the proof of Lemma 23 and the Taylor bound of Lemma 24 (pp. 70–72), used for the t ≤ 1 regime of Lemma 6 (p. 77); E[N_e(t)] = t is the renewal-measure identity.

import Mathlib
import Definitions.hex_d9.hex_7d.Def_GIGnBounds_Tail_Setting

open MeasureTheory ProbabilityTheory

namespace GIGnBounds.Tail

theorem eqCount_mgf_short (μS : Measure ℝ) [IsProbabilityMeasure μS] (hS : IsTimeLaw μS)
    (hS1 : mean μS = 1) (hS2 : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μS < ⊤)
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Option ℕ → Ω → ℝ) (hY : ∀ o, Measurable (Y o)) (hind : iIndepFun Y P)
    (h0 : P.map (Y none) = eqLaw μS) (h1 : ∀ j, P.map (Y (some j)) = μS)
    (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) (s : ℝ) (hs : |s| ≤ 1 / (16 * ∫ x, x ^ 2 ∂μS)) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (s * ((eqCount (Y none ω) (fun j => Y (some j) ω) t : ℝ) - t))) ∂P ≤
      ENNReal.ofReal (Real.exp (1600 * (∫ x, x ^ 2 ∂μS) ^ 2 * s ^ 2 * t)) := by sorry

end GIGnBounds.Tail

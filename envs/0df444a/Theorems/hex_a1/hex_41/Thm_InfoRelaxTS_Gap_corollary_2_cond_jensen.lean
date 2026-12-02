-- Prove2me | Theorems.hex_a1.hex_41.Thm_InfoRelaxTS_Gap_corollary_2_cond_jensen
-- name    : InfoRelaxTS.Gap.corollary_2_cond_jensen
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T09:21:33.917637+00:00
-- url     : https://prove2.me/theorems/a141bfa1-f852-570d-9788-8b12579b30ba
-- title:
--   Corollary 2: one pull at a time, valuing at $\mathbb E(X|\mathcal H)$ instead of $X$ lowers $\mathbb E\max_i\{(i-n)^+X+C_i\}$
-- statement:
--   This is Corollary 2 (eq. (142)) of Min, Maglaras and Moallemi.
--
--   Let $(\Omega,\mathcal F,P)$ be a probability space and $\mathcal H\subseteq\mathcal F$ a sub-$\sigma$-field. Let $X$ be an integrable random variable and $C_0,\dots,C_T$ integrable, $\mathcal H$-measurable random variables, so the $C_i$ are constants given $\mathcal H$. Then for every $n\ge0$,
--   $$
--   \mathbb E\Big[\max_{0\le i\le T}\big\{(i-n)^+X+C_i\big\}\Big]\;\ge\;\mathbb E\Big[\max_{0\le i\le T}\big\{\mathbb E(X\mid\mathcal H)\,\mathbf 1\{i\ge n+1\}+(i-n-1)^+X+C_i\big\}\Big].
--   $$
--
--   Read $i$ as the number of pulls of one arm. In the left side, every pull beyond the $n$-th is valued at $X$, the latest posterior mean of the arm. In the right side, the $(n+1)$-th pull is valued at $\mathbb E(X\mid\mathcal H)$ instead, with $\mathcal H$ containing only the first $n$ rewards of the arm and everything else. Iterating this one pull at a time interpolates from the IRS.FH bound $W^{\mathrm{IRS.FH}}$ to the IRS.V-Zero bound $W^{\mathrm{IRS.V\text{-}Zero}}$, proving $W^{\mathrm{IRS.FH}}\ge W^{\mathrm{IRS.V\text{-}Zero}}$ (Theorem 2, (152)–(162)).
--
--   **Formalization Note** $(i-n)^+$ and $(i-n-1)^+$ are truncated natural-number subtractions cast to $\mathbb R$. The maxima over $0\le i\le T$ are `Finset.sup'` over `Finset.range (T + 1)`, and $\mathbb E(X\mid\mathcal H)$ is `P[X|H]`. Integrability of the $C_i$ is assumed so that both expectations are finite; the paper's proof leaves this implicit.
-- source:
--   Min, Maglaras, Moallemi, Thompson Sampling with Information Relaxation Penalties, arXiv:1902.04251v2, Appendix D.3.2, Corollary 2, eq. (142) (proof (143)-(149)), pp. 57-58

import Mathlib

open MeasureTheory

namespace InfoRelaxTS.Gap

theorem corollary_2_cond_jensen {Ω : Type} (H : MeasurableSpace Ω) {m0 : MeasurableSpace Ω} (hH : H ≤ m0)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (C : ℕ → Ω → ℝ) (T n : ℕ)
    (hC : ∀ i, StronglyMeasurable[H] (C i)) (hCi : ∀ i, Integrable (C i) P)
    (hX : Integrable X P) :
    ∫ ω, (Finset.range (T + 1)).sup' Finset.nonempty_range_add_one
        (fun i => (if n < i then (P[X|H]) ω else 0) + ((i - n - 1 : ℕ) : ℝ) * X ω + C i ω) ∂P ≤
      ∫ ω, (Finset.range (T + 1)).sup' Finset.nonempty_range_add_one
        (fun i => ((i - n : ℕ) : ℝ) * X ω + C i ω) ∂P := by sorry

end InfoRelaxTS.Gap

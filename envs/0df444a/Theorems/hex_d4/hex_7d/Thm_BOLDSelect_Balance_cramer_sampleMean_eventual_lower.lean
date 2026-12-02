-- Prove2me | Theorems.hex_d4.hex_7d.Thm_BOLDSelect_Balance_cramer_sampleMean_eventual_lower
-- name    : BOLDSelect.Balance.cramer_sampleMean_eventual_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T16:05:55.743669+00:00
-- url     : https://prove2.me/theorems/d47d1269-e118-5403-bb4f-51c7fe8008ef
-- title:
--   Asymptotic Cramér lower bound: $P(|\bar y_m-\Psi'(l)|<\delta)\ge e^{-m(\Psi^*(\Psi'(l))+|l|\delta+\varepsilon)}$ eventually
-- statement:
--   **Asymptotic Cramér lower bound for the sample mean at tilted means.**
--
--   Let $F$ be a probability distribution on $\mathbb R$ with cumulant generating function $\Psi(\lambda)=\log\int e^{\lambda w}\,F(dw)$, let $l$ be an interior point of the set where $\int e^{\lambda w}F(dw)<\infty$, and let $v=\Psi'(l)$ be the corresponding tilted mean. For every $\delta>0$ and every $\varepsilon>0$, there is $M$ such that for all $m\ge M$,
--   $$P\Big(\Big|\frac1m\sum_{i=1}^m y_i-v\Big|<\delta\Big)\ \ge\ \exp\!\Big(-m\big(l\,v-\Psi(l)+|l|\,\delta+\varepsilon\big)\Big),$$
--   where $y_1,\dots,y_m$ are i.i.d. with law $F$.
--
--   Equivalently,
--   $$\liminf_{m\to\infty}\frac1m\log P\big(|\bar y_m-v|<\delta\big)\ \ge\ -\big(l\,v-\Psi(l)\big)-|l|\,\delta .$$
--   Since $l\,v-\Psi(l)=\Psi^*(v)$ is the Legendre transform of $\Psi$ at $v=\Psi'(l)$, letting $\delta\to0$ gives the large-deviations lower bound $-\Psi^*(v)$ for open neighbourhoods of $v$. This is the lower half of the Gärtner–Ellis (Cramér) theorem that the paper invokes on p. 3370 to identify the pairwise rate (3) with the formula (4). The upper half is the Chernoff bound (`sampleMean_cramer_upper`).
--
--   **Formalization Note.** $\Psi$ is `cgf id F` and $v$ is `deriv (cgf id F) l`. The phrase "for all $m\ge M$" is written `∀ᶠ m in atTop`. The probability is the `Measure.pi` product measure of the set, in `ℝ≥0∞`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2, p. 3370: the Gärtner–Ellis theorem applied to derive eq. (4) (lower-bound half: asymptotic Cramér lower bound at tilted means; Dembo and Zeitouni 2009, Section 2.2.1, proof of Cramér's theorem, lower bound)

import Theorems.hex_f5.hex_65.Thm_BOLDSelect_Balance_cramer_sampleMean_lower_bound

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

theorem cramer_sampleMean_eventual_lower (F : Measure ℝ) [IsProbabilityMeasure F] (l : ℝ)
    (hl : l ∈ interior (integrableExpSet id F)) (δ : ℝ) (hδ : 0 < δ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      ENNReal.ofReal (Real.exp (-(m * (l * deriv (cgf id F) l - cgf id F l + |l| * δ + ε)))) ≤
        (Measure.pi fun _ : Fin m => F) {y | |(∑ i, y i) / m - deriv (cgf id F) l| < δ} := by sorry

end BOLDSelect.Balance

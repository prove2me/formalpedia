-- Prove2me | Theorems.hex_63.hex_bc.Thm_BOLDSelect_Balance_pairwise_sampleMean_lower_bound
-- name    : BOLDSelect.Balance.pairwise_sampleMean_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T16:09:19.441219+00:00
-- url     : https://prove2.me/theorems/63bca65d-9db1-5004-8188-2942d7a5d049
-- title:
--   Pairwise lower bound: $P(\theta_x\le\theta_y)\ge F_x^{\otimes m_1}(|\bar z-u|<\delta)\,F_y^{\otimes m_2}(|\bar z-u'|<\delta)$
-- statement:
--   **Lower bound for a pairwise false-selection probability by two independent sample-mean windows.**
--
--   Consider the sampling model of the paper: $W_{x,k}$ is the $k$-th observation of system $x$, the observations are mutually independent, and every $W_{x,k}$ has law $F_x$. Let $x\neq y$ be two systems with $m_1$ and $m_2$ samples, and write
--   $$\theta_x=\frac1{m_1}\sum_{k<m_1}W_{x,k},\qquad\theta_y=\frac1{m_2}\sum_{k<m_2}W_{y,k}$$
--   for their sample means. For all reals $u,u',\delta$ with $u+2\delta\le u'$,
--   $$P(\theta_x\le\theta_y)\ \ge\ F_x^{\otimes m_1}\Big(\Big|\frac1{m_1}\sum_{i}z_i-u\Big|<\delta\Big)\cdot F_y^{\otimes m_2}\Big(\Big|\frac1{m_2}\sum_{i}z_i-u'\Big|<\delta\Big).$$
--
--   This reduces the lower bound on the pairwise probability $P(\theta_x\le\theta_y)$ to two one-system Cramér lower bounds. The probability $P(\theta_x\le\theta_y)$ is the one whose exponential decay rate is $G_x$ in the paper's equations (3)–(4), p. 3370. Combined with `cramer_sampleMean_eventual_lower`, choosing $u$ and $u'$ as tilted means gives the lower half of the Gärtner–Ellis identification of the pairwise rate: $\liminf\frac1n\log P(\theta_x\le\theta_y)\ge-\big(\alpha_x I_x(u)+\alpha_y I_y(u')\big)$ for $u\le u'$.
--
--   **Formalization Note.** The sampling model is the structure `ObsArray P F W` (measurability, laws, and joint independence over $(x,k)$). Sample means are written as sums over `Finset.range` divided by the counts, as in `pairwise_chernoff_bound`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2, p. 3370: the Gärtner–Ellis theorem applied to derive eq. (4) (lower-bound half: pairwise lower bound via independent sample-mean windows; Dembo and Zeitouni 2009, Section 2.2.1, proof of Cramér's theorem, lower bound)

import Mathlib
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem pairwise_sampleMean_lower_bound {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Fin M → Measure ℝ) (W : Fin M → ℕ → Ω → ℝ)
    (hW : ObsArray P F W) (x y : Fin M) (hxy : x ≠ y) (m₁ m₂ : ℕ) (u u' δ : ℝ)
    (huu : u + 2 * δ ≤ u') :
    (Measure.pi fun _ : Fin m₁ => F x) {z | |(∑ i, z i) / m₁ - u| < δ} *
        (Measure.pi fun _ : Fin m₂ => F y) {z | |(∑ i, z i) / m₂ - u'| < δ} ≤
      P {ω | (∑ k ∈ Finset.range m₁, W x k ω) / m₁ ≤
        (∑ k ∈ Finset.range m₂, W y k ω) / m₂} := by sorry

end BOLDSelect.Balance

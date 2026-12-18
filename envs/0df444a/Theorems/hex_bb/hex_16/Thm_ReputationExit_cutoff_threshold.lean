-- Prove2me | Theorems.hex_bb.hex_16.Thm_ReputationExit_cutoff_threshold
-- name    : ReputationExit.cutoff_threshold
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:32:08.616226+00:00
-- url     : https://prove2.me/theorems/bb1614ca-4197-5092-bb85-f1e2103d932b
-- title:
--   Regime-change threshold of a cutoff attack profile
-- statement:
--   Consider the regime-change game in which a dissident observes the signal $x_i=\theta+\varsigma\varepsilon_i$, where $\varsigma>0$ and the noise $\varepsilon_i$ has a strictly positive, integrable density $q$ with $\int q=1$. Suppose every dissident uses the cutoff strategy $s(x_i)=\mathbf 1\{x_i<x\}$. At strength $\theta$ the aggregate attack is then
--   $$A_x(\theta)=\int \mathbf 1\{\theta+\varsigma e<x\}\,q(e)\,de=F_\varepsilon\Big(\frac{x-\theta}{\varsigma}\Big).$$
--
--   **Claim.** There is a strictly increasing function $\hat\theta:\mathbb R\to\mathbb R$ such that, for every cutoff $x$ and every strength $\theta$,
--   $$\theta\le A_x(\theta)\iff\theta\le\hat\theta(x).$$
--
--   The regime is overthrown exactly when the strength lies below the threshold $\hat\theta(x)$, which is the unique solution of $F_\varepsilon((x-\theta)/\varsigma)=\theta$. A higher cutoff means more attackers and hence a higher threshold. Composing $\hat\theta$ with a decreasing equilibrium cutoff $x^*(c)$ gives the decreasing success threshold $\theta^*(c)$ of Proposition 5(2).
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Appendix, Proof of Proposition 5, p. 35 ("Regime change only occurs if F_x(x*(c)|θ) > θ, so θ*(c) is implicitly defined by the equation F_x(x*(c)|θ) − θ = 0") and Proposition 5(2), p. 21

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

namespace ReputationExit

open MeasureTheory Set

theorem cutoff_threshold (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hqpos : ∀ x, 0 < G.q x)
    (hqi : Integrable G.q) (hq1 : ∫ x, G.q x = 1) :
    ∃ θh : ℝ → ℝ, StrictMono θh ∧
      ∀ x θ, θ ≤ G.attackMass ς (RegimeGame.cutoff x).1 θ ↔ θ ≤ θh x := by sorry

end ReputationExit

-- Prove2me | Theorems.hex_95.hex_2d.Thm_ReputationExit_cstar_zero_survival_bounds
-- name    : ReputationExit.cstar_zero_survival_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:29:12.948125+00:00
-- url     : https://prove2.me/theorems/952d48a1-929a-53c5-ba4a-9a6c54f77163
-- title:
--   Survival of the limit commitment action: $1-S(c^*)\lesssim \mathrm{var}$ with deterrence, $S(c^*)\lesssim\mathrm{var}$ without
-- statement:
--   Quantitative survival bounds for the limit commitment actions of the regime (Luo, *Reputation in the Shadow of Exit*, p. 4 and Section 5.2, p. 22).
--
--   **Setting.** Consider the regime game with a cost $\kappa$ that is continuous and strictly increasing on $[0,\bar c]$, with $\kappa(0)=0$ and $\kappa(\bar c)>1$. Assume Assumption 3 holds at all noise levels in some interval $(0,\varsigma_1)$, and that the prior density $p$ of $\theta$ has mean $\mu$ and finite variance $\mathrm{var}=\int(\theta-\mu)^2p(\theta)\,d\theta$. For a punishment $c$, write
--
--   $$
--   S(c)=P\Big(\theta\ge\frac1{1+c}\Big)=\int_{1/(1+c)}^\infty p(\theta)\,d\theta
--   $$
--
--   for the limit survival probability under commitment to $c$. Let $c^*(0)$ be the set of limit commitment actions.
--
--   **Statement.**
--
--   1. **Deterrence.** Suppose $c_1\in[0,\bar c]$ is affordable ($\kappa(c_1)<1$) and deters with margin $\eta>0$, i.e. $\frac1{1+c_1}+\eta\le\mu$, and suppose $\mathrm{var}\le\eta^2/2$. Then every $c^*\in c^*(0)$ satisfies
--   $$
--   1-S(c^*)\le\frac{2\,\mathrm{var}}{\eta^2\,(1-\kappa(c_1))}.
--   $$
--   2. **No deterrence.** Suppose $\eta>0$ and every affordable $c\in[0,\bar c]$ satisfies $\mu+\eta\le\frac1{1+c}$. Then every $c^*\in c^*(0)$ satisfies
--   $$
--   S(c^*)\le\frac{\mathrm{var}}{\eta^2}.
--   $$
--
--   As the prior variance vanishes, the regime committed to $c^*$ survives each period with probability close to one in the first case and close to zero in the second. Its expected lifetime $1/(1-S(c^*))$ therefore becomes unbounded in the first case and tends to a single period in the second. This is the dramatic difference in length of survival that the source describes.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, p. 4 (Introduction: "length of survival"); Section 5.2, pp. 21-22 (c*(0), Theorem 2); footnote 19, p. 19

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

/-- Luo, arXiv:2404.18884v8, p. 4 ("observed equilibrium play jumps at the risk-dominant threshold ... regimes can differ dramatically ex-post in ... (2) length of survival") and Section 5.2, p. 22 (Theorem 2: survival with high probability vs. death almost surely), quantitatively, for priors satisfying Assumption 3 with finite variance: the limit survival probability S(c*) = P(θ ≥ 1/(1+c*)) of every c* ∈ c*(0) satisfies 1 - S(c*) ≤ 2 var/(η² (1-κ(c1))) if an affordable c1 deters with margin η (1/(1+c1) + η ≤ μ, var ≤ η²/2), and S(c*) ≤ var/η² if every affordable action misses the mean by at least η. -/
theorem cstar_zero_survival_bounds (G : RegimeGame) (hκ : G.CostStanding) (ς1 : ℝ) (hς1 : 0 < ς1)
    (hA3 : ∀ ς ∈ Set.Ioo 0 ς1, G.Assumption3 ς)
    (hvar : Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ)) :
    (∀ c1 ∈ Set.Icc 0 G.cmax, G.kappa c1 < 1 → ∀ η > 0, 1 / (1 + c1) + η ≤ G.mu →
      G.variance ≤ η ^ 2 / 2 →
      ∀ c ∈ G.cstarZero,
        1 - ∫ θ in Set.Ici (1 / (1 + c)), G.p θ ≤ 2 * G.variance / (η ^ 2 * (1 - G.kappa c1))) ∧
    (∀ η > 0, (∀ c ∈ Set.Icc 0 G.cmax, G.kappa c < 1 → G.mu + η ≤ 1 / (1 + c)) →
      ∀ c ∈ G.cstarZero, ∫ θ in Set.Ici (1 / (1 + c)), G.p θ ≤ G.variance / η ^ 2) := by sorry

end ReputationExit

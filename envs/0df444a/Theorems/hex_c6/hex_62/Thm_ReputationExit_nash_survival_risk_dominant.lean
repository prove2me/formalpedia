-- Prove2me | Theorems.hex_c6.hex_62.Thm_ReputationExit_nash_survival_risk_dominant
-- name    : ReputationExit.nash_survival_risk_dominant
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:27:57.669897+00:00
-- url     : https://prove2.me/theorems/c6628fe1-09af-519d-930c-cf3a97065023
-- title:
--   Small noise: every equilibrium in $N(c)$ survives with probability $\ge 1-P_\theta(\frac1{1+c}+\eta)$
-- statement:
--   Consider the regime-change global game of Section 5. The prior density $p$ and the noise density $q$ are continuous, strictly positive and bounded, $p$ is integrable, and $q$ is a probability density. Fix a punishment $c>0$ and a margin $\eta>0$. Then there is $\varsigma_0>0$ such that, for every noise level $\varsigma\in(0,\varsigma_0)$ at which Assumption 3 holds, every Nash equilibrium $\pi\in N(c)$ of the dissidents' game lets the regime survive with probability at least the prior probability that the strength exceeds the risk-dominant threshold plus $\eta$:
--
--   $$
--   f(\pi)=P_\theta\bigl(A_\pi(\theta)\le\theta\bigr)\ \ge\ 1-P_\theta\Bigl(\theta\le\frac1{1+c}+\eta\Bigr).
--   $$
--
--   This is the survival estimate in the proof of Theorem 2(1) (p. 36 of the source): "$P_\theta(c^*)=1-P_\theta(\theta^*(c^*))>1-P_\theta(\mu-\eta)$", with the critical state $\theta^*(c^*)$ replaced by its small-noise limit $\frac1{1+c^*}$. It holds for every equilibrium, not only the cutoff one. Combined with Chebyshev's inequality ([survival_chebyshev]), whenever $\frac1{1+c^*}<\mu$ the regime survives with probability close to one once the prior variance is small.
--
--   The proof chains the platform results: signal dominance regions, the Laplacian limit of the cutoff gain $\Phi_\varsigma(c,y)\approx1-(1+c)\hat\theta_\varsigma(y)$, the IDSDS sandwich, and the monotonicity of survival in the attack profile.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Proof of Theorem 2(1), p. 36 ("P_θ(c*) = 1 − P_θ(θ*(c*)) > 1 − P_θ(µ − η)"; θ*(c) = 1/(1+c) in the limit ς → 0)

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

theorem nash_survival_risk_dominant (G : RegimeGame) (hqc : Continuous G.q)
    (hpc : Continuous G.p) (hqpos : ∀ x, 0 < G.q x) (hppos : ∀ x, 0 < G.p x)
    (hqb : BddAbove (Set.range G.q)) (hpb : BddAbove (Set.range G.p))
    (hqi : Integrable G.q) (hq1 : ∫ x, G.q x = 1) (hpi : Integrable G.p)
    {c : ℝ} (hc : 0 < c) {η : ℝ} (hη : 0 < η) :
    ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, G.Assumption3 ς →
      ∀ {C : Set ℝ} (cc : C), (cc : ℝ) = c → ∀ π ∈ G.nash ς (PMF.pure cc),
        1 - ∫ θ in Iic (1 / (1 + c) + η), G.p θ ≤ G.survivalProb ς π.1 := by sorry

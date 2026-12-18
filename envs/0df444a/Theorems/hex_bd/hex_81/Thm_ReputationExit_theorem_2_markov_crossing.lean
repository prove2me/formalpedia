-- Prove2me | Theorems.hex_bd.hex_81.Thm_ReputationExit_theorem_2_markov_crossing
-- name    : ReputationExit.theorem_2_markov_crossing
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-18T10:43:56.744718+00:00
-- url     : https://prove2.me/theorems/bd810800-c118-5b95-838f-914800bb9d85
-- title:
--   Theorem 2(1): single crossing of $\Phi(c^*,\cdot)$
-- statement:
--   This is the global-games uniqueness step used in the first statement of Theorem 2: for a precise enough prior and precise enough signals, **the cutoff gain $\Phi(c^*,\cdot)$ crosses zero exactly once**.
--
--   **Setting.** Work in the regime-change game of Section 5 with cost function $\kappa$ on $[0,\bar c]$ (continuous, strictly increasing, $\kappa(0)=0$, $\kappa(\bar c)>1$), noise density $q$, prior mean $\mu$, and a family of prior densities $P_\tau$ indexed by their variance $\tau$. Fix $c^*\neq0$. For $\tau$ and $\varsigma$ let $G$ be the game with prior $P_\tau$, and assume
--
--   1. Assumption 3 holds at noise level $\varsigma$, $(\theta-\mu)^2P_\tau(\theta)$ is integrable and $\operatorname{var}(\theta)=\tau$;
--   2. $c^*\in c^*(0)$.
--
--   For a cutoff $y$ let $\Phi(c,y)$ be the interim gain from attacking rather than not, at signal $y$, when the cost of a failed attack is $c$ and all other dissidents attack exactly when their signal is below $y$:
--   $$\Phi(c,y)=\mathbb E\big[(1+c)\,\mathbf 1\{\theta<A_y(\theta)\}-c\ \big|\ x=y\big],$$
--   where $A_y(\theta)$ is the mass of attackers at state $\theta$.
--
--   **Statement.** There are $\bar\tau>0$ and $\bar\varsigma(\tau)>0$ with $\bar\varsigma(\tau)\to0$ as $\tau\downarrow0$ such that, whenever $0<\tau<\bar\tau$, $0<\varsigma<\bar\varsigma(\tau)$ and $\frac1{1+c^*}<\mu$, there is $x^*$ with
--   $$\Phi(c^*,y)>0\ \text{ for } y<x^*,\qquad \Phi(c^*,y)<0\ \text{ for } y>x^* .$$
--
--   In the paper this is the property "$\Phi(c',\cdot)$ is positive below the lower dominance region and has a unique zero" (proof of Proposition 5, pp. 35-36). With the dominance regions it implies that the cutoff strategy $\mathbf 1\{x<x^*\}$ is the essentially unique strategy surviving iterated deletion of strictly dominated strategies at $c^*$, and hence that $N(c^*)$ is single-valued, as used in the proof of Theorem 2.
--
--   **Formalization Note.** `G.gain ς c (RegimeGame.cutoff y).1 y` is $\Phi(c,y)$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Proposition 5 (pp. 20-21) and its proof (pp. 35-36: "Since Φ(c′,·) is positive below the lower dominance region and has a unique zero"), as used in the proof of Theorem 2, first statement (p. 36)

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

theorem theorem_2_markov_crossing (cmax : ℝ) (hcmax : 0 < cmax) (kappa q : ℝ → ℝ)
    (mu cstar : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hcstar : cstar ≠ 0) (P : ℝ → ℝ → ℝ) :
    ∃ τbar > 0, ∃ ςbar : ℝ → ℝ,
      (∀ τ ∈ Set.Ioo (0 : ℝ) τbar, 0 < ςbar τ) ∧ Tendsto ςbar (𝓝[>] 0) (𝓝 0) ∧
      ∀ τ ∈ Set.Ioo (0 : ℝ) τbar, ∀ ς : ℝ,
        let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, P τ, q⟩
        G.Assumption3 ς → Integrable (fun θ => (θ - mu) ^ 2 * P τ θ) →
        G.variance = τ → 0 < ς → ς < ςbar τ →
        cstar ∈ G.cstarZero →
        (1 / (1 + cstar) < mu → ∃ xs : ℝ,
          (∀ y < xs, 0 < G.gain ς cstar (RegimeGame.cutoff y).1 y) ∧
          (∀ y, xs < y → G.gain ς cstar (RegimeGame.cutoff y).1 y < 0)) := by sorry

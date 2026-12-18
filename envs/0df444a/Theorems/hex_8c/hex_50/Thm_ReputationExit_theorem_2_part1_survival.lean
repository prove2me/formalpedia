-- Prove2me | Theorems.hex_8c.hex_50.Thm_ReputationExit_theorem_2_part1_survival
-- name    : ReputationExit.theorem_2_part1_survival
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:59:10.139178+00:00
-- url     : https://prove2.me/theorems/8c50b008-53fe-5cac-81d1-2935e50be073
-- title:
--   Theorem 2(1), survival clause: if $\frac1{1+c^*}<\mu$, every $a^*\in N(c^*)$ has $f(a^*)>1-\eta$
-- statement:
--   This is the **survival clause of the first statement of Theorem 2** (risk-dominant threshold below the mean strength: the regime survives).
--
--   Fix the cost $\kappa$ (continuous and strictly increasing on $[0,\bar c]$, $\kappa(0)=0$, $\kappa(\bar c)>1$), the noise density $q$, the mean strength $\mu$, a commitment action $c^*\neq0$ and a family $P_\tau$ of strength densities indexed by $\tau$. For every $\eta>0$ there are $\bar\tau>0$ and a function $\bar\varsigma(\tau)>0$ with $\bar\varsigma(\tau)\to0$ as $\tau\downarrow0$ such that the following holds. Let $\tau\in(0,\bar\tau)$ and let $\varsigma$ be a noise level with
--
--   1. Assumption 3 for $(q,P_\tau,\varsigma)$, $\operatorname{var}_{P_\tau}(\theta)=\tau$ (with $(\theta-\mu)^2P_\tau(\theta)$ integrable),
--   2. $0<\varsigma<\bar\varsigma(\tau)$, and $c^*\in c^*(0)$.
--
--   In the reputation game with long-run actions $C=\{0,c^*\}$, if
--
--   $$
--   \frac{1}{1+c^*}<\mu,
--   $$
--
--   then the dissidents' game against the commitment action has an equilibrium, $N(c^*)\neq\emptyset$, and every equilibrium $a^*(c^*)\in N(c^*)$ lets the regime survive with high probability:
--
--   $$
--   f\bigl(a^*(c^*)\bigr)>1-\eta .
--   $$
--
--   Together with the Markov clause ($\underline U^M=V^*$), this is the first statement of Theorem 2: when the risk-dominant critical state of the commitment action lies below the mean strength and the prior is concentrated, committing to $c^*$ almost eliminates the exit probability.
--
--   **Formalization Note** The hypotheses, quantifier order and encodings are exactly those of the platform statement of Theorem 2 (theorem_2), restricted to the clause "$N(c^*)$ is nonempty and every element has survival $>1-\eta$" of its first conclusion.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Theorem 2 (first statement), p. 22; proof p. 36 ("Pθ(c*) = 1−Pθ(θ*(c*)) > 1−Pθ(µ−η) ≥ 1− var(θ)/η² > 1− τ/η²"; "the exit probability vanishes as τ→0")

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

theorem theorem_2_part1_survival (cmax : ℝ) (hcmax : 0 < cmax) (kappa q : ℝ → ℝ)
    (mu cstar : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hcstar : cstar ≠ 0) (P : ℝ → ℝ → ℝ) :
    ∀ η > 0, ∃ τbar > 0, ∃ ςbar : ℝ → ℝ,
      (∀ τ ∈ Set.Ioo (0 : ℝ) τbar, 0 < ςbar τ) ∧ Tendsto ςbar (𝓝[>] 0) (𝓝 0) ∧
      ∀ τ ∈ Set.Ioo (0 : ℝ) τbar, ∀ ς : ℝ,
        let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, P τ, q⟩
        G.Assumption3 ς → Integrable (fun θ => (θ - mu) ^ 2 * P τ θ) →
        G.variance = τ → 0 < ς → ς < ςbar τ →
        cstar ∈ G.cstarZero →
        let E := G.toEnv ς {0, cstar} (by simp)
        let cs : E.C := ⟨cstar, by simp [E, RegimeGame.toEnv]⟩
        ∀ p0 ∈ Set.Ioo (0 : ℝ) 1,
          (1 / (1 + cstar) < mu →
            (E.resp (PMF.pure cs)).Nonempty ∧ ∀ π ∈ E.resp (PMF.pure cs), 1 - η < E.surv π cs) := by sorry

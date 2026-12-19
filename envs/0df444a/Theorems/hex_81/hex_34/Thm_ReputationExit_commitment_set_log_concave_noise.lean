-- Prove2me | Theorems.hex_81.hex_34.Thm_ReputationExit_commitment_set_log_concave_noise
-- name    : ReputationExit.commitment_set_log_concave_noise
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:44:50.970028+00:00
-- url     : https://prove2.me/theorems/81344463-1d7b-5f1c-82db-abe14004ee73
-- title:
--   Log-concave noise, $C^1$ prior: $c^*(\varsigma)$ and $c^*(0)$ are nonempty and $c^*(0)$ maximizes the limit value $W$
-- statement:
--   For log-concave noise and a smooth symmetric prior, the regime's optimal commitment problem is well-posed in the small-noise limit. Optimal commitments exist for small noise, their limit set $c^*(0)$ is nonempty, and every limit commitment maximizes an explicit limit value (Luo, *Reputation in the Shadow of Exit*, p. 21, definition of $c^*(0)$ and the claims following it; footnote 22, p. 22).
--
--   **Setting.** This is the regime-change game of Section 5 with punishment levels $c\in[0,\bar c]$. The cost $\kappa$ is continuous and strictly increasing on $[0,\bar c]$, with $\kappa(0)=0$, $\kappa(\bar c)>1$ and $\kappa'(0)=0$. The strength $\theta$ has prior density $p$, and signals are $x=\theta+\varsigma e$ with noise density $q$. For each $\varsigma>0$, $c^*(\varsigma)$ is the set of lower Stackelberg actions of the $\varsigma$-game, and
--   $$
--   c^*(0)=\limsup_{\varsigma\to0}c^*(\varsigma)
--   $$
--   is the set of subsequential limits of selections.
--
--   **Hypotheses.**
--
--   1. Noise: $q$ is continuous with $0<q\le Q$, integrable with $\int q=1$, symmetric, differentiable with continuous derivative $|q'|\le Q'$, and log-concave in the form $q(u_2+d)q(u_1)\le q(u_1+d)q(u_2)$ for $u_1\le u_2$, $d\ge0$. Examples are the normal and logistic densities.
--   2. Prior: $p$ is $C^1$ with $|p'|\le M$, strictly positive, bounded, integrable with $\int p=1$, symmetric about $\mu\in(0,1)$, and $\int(\theta-\mu)^2p(\theta)\,d\theta<\infty$.
--
--   **Statement.** Write $S(c)=P(\theta\ge\frac1{1+c})$ and
--   $$
--   W(c)=\frac{S(c)\,(1-\kappa(c))}{1-S(c)} .
--   $$
--   Then:
--
--   1. there is $\varsigma_0>0$ such that $c^*(\varsigma)\neq\emptyset$ for every $\varsigma\in(0,\varsigma_0)$;
--   2. $c^*(0)\neq\emptyset$;
--   3. every $c\in c^*(0)$ maximizes $W$ over $[0,\bar c]$.
--
--   Items 1 and 2 are the claims on p. 21 that $c^*(\varsigma)$ is well-defined and nonempty and hence so is $c^*(0)$. Item 3 makes precise the "continuity of the problem in parameters" invoked there: $W(c)$ is the limit, as the noise vanishes, of the regime's commitment value at $c$. No Assumption 3 hypothesis is needed.
--
--   **Formalization Note.** The game is `⟨cmax, hcmax, kappa, mu, p, q⟩`. `commitmentSet ς` is $c^*(\varsigma)$ and `cstarZero` is $c^*(0)$. $S(c)$ is written as the set integral of $p$ over $[\frac1{1+c},\infty)$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, p. 21 (definition of c*(0) and the nonemptiness/continuity claims after it); footnote 22, p. 22; Assumption 3, p. 20

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

/-- Luo, arXiv:2404.18884v8, p. 21 ("c*(ς) is well-defined and nonempty for each ς and hence so must c*(0)", and the continuity in parameters invoked after the definition of c*(0)), with footnote 22 (κ'(0) = 0), for log-concave C¹ noise and a C¹ symmetric prior with bounded derivative and finite variance: c*(ς) is nonempty for all small ς, c*(0) is nonempty, and every c ∈ c*(0) maximizes W(c) = S(c)(1-κ(c))/(1-S(c)), S(c) = P(θ ≥ 1/(1+c)), over [0, c̄]. -/
theorem commitment_set_log_concave_noise (q q' : ℝ → ℝ) (Q Q' : ℝ) (hqc : Continuous q) (hqpos : ∀ e, 0 < q e)
    (hqle : ∀ e, q e ≤ Q) (hqi : Integrable q) (hq1 : ∫ e, q e = 1) (hqs : ∀ e, q (-e) = q e)
    (hqd : ∀ e, HasDerivAt q (q' e) e) (hq'c : Continuous q') (hq'le : ∀ e, |q' e| ≤ Q')
    (hmlr : ∀ u1 u2 d : ℝ, u1 ≤ u2 → 0 ≤ d → q (u2 + d) * q u1 ≤ q (u1 + d) * q u2)
    (cmax : ℝ) (hcmax : 0 < cmax) (kappa p : ℝ → ℝ) (mu : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hκ' : HasDerivAt kappa 0 0)
    (hp : ContDiff ℝ 1 p) (M : ℝ) (hM : ∀ x, |deriv p x| ≤ M) (hpos : ∀ θ, 0 < p θ)
    (hbdd : BddAbove (Set.range p)) (hint : Integrable p) (hone : ∫ θ, p θ = 1)
    (hsymm : ∀ x, p (mu + x) = p (mu - x)) (hmu : mu ∈ Set.Ioo (0 : ℝ) 1)
    (hvar : Integrable (fun θ => (θ - mu) ^ 2 * p θ)) :
    let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, p, q⟩
    (∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, (G.commitmentSet ς).Nonempty) ∧
      G.cstarZero.Nonempty ∧
      ∀ c ∈ G.cstarZero, ∀ c' ∈ Set.Icc 0 cmax,
        (∫ θ in Set.Ici (1 / (1 + c')), p θ) * (1 - kappa c') /
            (1 - ∫ θ in Set.Ici (1 / (1 + c')), p θ) ≤
          (∫ θ in Set.Ici (1 / (1 + c)), p θ) * (1 - kappa c) /
            (1 - ∫ θ in Set.Ici (1 / (1 + c)), p θ) := by sorry

end ReputationExit

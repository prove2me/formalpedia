-- Prove2me | Theorems.hex_5b.hex_7a.Thm_ReputationExit_c1_prior_regular
-- name    : ReputationExit.c1_prior_regular
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:50:10.599737+00:00
-- url     : https://prove2.me/theorems/5b7a3b27-0c37-548e-b24b-c76adfd02d24
-- title:
--   $C^1$ densities with bounded derivative are Lipschitz and log-smooth
-- statement:
--   A continuously differentiable density with bounded derivative satisfies the two regularity conditions under which the single-crossing step of Theorem 2 has been proved.
--
--   Let $p : \mathbb R \to \mathbb R$ be continuously differentiable with $|p'(x)| \le M$ for all $x$, and let $\theta$ be a point with $p(\theta) > 0$. Then:
--
--   1. $p$ is $M$-Lipschitz: $|p(s) - p(t)| \le M\,|s - t|$ for all $s, t$;
--   2. $\log p$ is strictly differentiable at $\theta$, with derivative $p'(\theta)/p(\theta)$:
--   $$\log p(s) - \log p(t) - \frac{p'(\theta)}{p(\theta)}(s - t) = o(|s - t|) \qquad (s, t \to \theta).$$
--
--   These are the hypotheses of [theorem_2_markov_crossing_lipschitz](p2m:theorem/f5a18e6c-13cd-53fe-8a2b-0e7e024f911f), so that theorem applies to every family of smooth priors with bounded derivative: normal, logistic, Student-$t$ and other standard densities.
-- source:
--   Reputation in the Shadow of Exit (mission resource), regularity of the prior needed for the single-crossing step in the proofs of Proposition 5 (p. 35) and Theorem 2 (p. 36)

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Basic

set_option autoImplicit false

namespace ReputationExit

theorem c1_prior_regular (p : ℝ → ℝ) (hp : ContDiff ℝ 1 p) {M : ℝ}
    (hM : ∀ x, |deriv p x| ≤ M) {θ : ℝ} (hθ : 0 < p θ) :
    (∀ s t, |p s - p t| ≤ M * |s - t|) ∧
    HasStrictDerivAt (fun x => Real.log (p x)) (deriv p θ / p θ) θ := by sorry

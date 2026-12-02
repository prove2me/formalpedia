-- Prove2me | Theorems.hex_9f.hex_33.Thm_GPhNGIDiffusion_EMError_lemma_A_2_irreducible
-- name    : GPhNGIDiffusion.EMError.lemma_A_2_irreducible
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:50:19.795946+00:00
-- url     : https://prove2.me/theorems/9f334818-5482-5075-9b6b-9e0e5dedb56d
-- title:
--   Lemma A.2 (irreducibility): $\tilde P^k_\eta(x,\bar B(y,r))>0$ for $k\ge1$
-- statement:
--   This is the irreducibility part of Lemma A.2.
--
--   Let $\tilde P_\eta$ be the one-step transition of the Euler–Maruyama chain (1.2) with step $\eta>0$, i.e. $\tilde P_\eta(x,\cdot)$ is the law of $x+g(x)\eta+\sqrt\eta\,\sigma\xi$ with $\xi$ a standard Gaussian vector in $\mathbb R^d$, and let $\tilde P^k_\eta$ be its $k$-step transition. Then for all $x,y\in\mathbb R^d$, every $r>0$ and every $k\ge1$,
--
--   $$
--   \tilde P_\eta^k\big(x,\bar B(y,r)\big)>0,
--   $$
--
--   where $\bar B(y,r)$ is the closed ball of radius $r$ about $y$.
--
--   Together with the strong Feller property, irreducibility gives uniqueness of the invariant measure of the chain in Proposition 2.1.
--
--   **Formalization Note** $\tilde P^k_\eta(x,\cdot)$ is `emLaw M.drift M.σ η (Measure.dirac x) k`, the law of the chain after $k$ steps started at $x$. The matrix $\sigma$ is invertible by the uniform ellipticity of the model.
-- source:
--   Jin, Pang, Xu & Xu, An Approximation to the Invariant Measure of the Limiting Diffusion of G/Ph/n+GI Queues in the Halfin-Whitt Regime and Related Asymptotics, arXiv:2209.07361v1, p. 24, Lemma A.2 (irreducibility); proof p. 27, part (ii)

import Mathlib
import Definitions.hex_94.hex_f8.Def_EthierKurtz_SDEState
import Definitions.hex_0a.hex_d4.Def_GPhNGIDiffusion_EMError_Model
import Definitions.hex_3e.hex_4c.Def_GPhNGIDiffusion_EMError_EulerMaruyama

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.EMError

theorem lemma_A_2_irreducible {d : ℕ} (M : Model d) (η : ℝ) (hη : 0 < η) :
    ∀ k : ℕ, 1 ≤ k → ∀ (x y : EthierKurtz.SDEState d) (r : ℝ), 0 < r →
      0 < emLaw M.drift M.σ η (Measure.dirac x) k (Metric.closedBall y r) := by sorry

end GPhNGIDiffusion.EMError

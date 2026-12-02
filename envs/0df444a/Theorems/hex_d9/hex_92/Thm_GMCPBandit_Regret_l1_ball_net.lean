-- Prove2me | Theorems.hex_d9.hex_92.Thm_GMCPBandit_Regret_l1_ball_net
-- name    : GMCPBandit.Regret.l1_ball_net
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:34:39.723561+00:00
-- url     : https://prove2.me/theorems/d992b5bc-ee96-5acb-abd9-94cef2e64137
-- title:
--   Finite $\eta$-net of the $\ell_1$-ball $\{\|\xi\|_1\le b\}$ inside the ball
-- statement:
--   Let $d\ge0$, $b\ge0$ and $\eta>0$, and let $B_b=\{\xi\in\mathbb R^d:\|\xi\|_1\le b\}$ be the feasible set of A.1. There is a finite set $\mathcal N\subseteq B_b$ such that
--   $$\forall\,\xi\in B_b\ \ \exists\,\xi'\in\mathcal N:\qquad\|\xi-\xi'\|_1\le\eta.$$
--
--   The set $B_b$ is compact, so such a net exists. This lemma also requires the net to lie inside $B_b$ itself. That matters in the bandit analysis: the restricted eigenvalue condition A.4 and the derivative bounds of A.5 are only available at feasible points. The sample-Hessian concentration at finitely many points of $\mathcal N$, together with the Lipschitz continuity of $f''$ from A.5, then gives curvature uniformly over $B_b$, as needed for the curvature step of Lemma EC.9 (the expected Hessian is evaluated at intermediate points $\xi$ between $\beta_k$ and the estimate).
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, pp. ec18–ec19, Lemma EC.9 (proof of Proposition 4): the Hessian bound must hold at the intermediate (random) points ξ of the feasible set B_b = {‖β‖₁ ≤ b} (A.1, p. 8); a finite net reduces this to finitely many fixed points

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

/-- **A finite `η`-net of the feasible `ℓ₁`-ball** (used to make the Hessian concentration of
Lemma EC.9 uniform over the feasible set `B_b`). For `b ≥ 0` and `η > 0` there is a finite set `N`
of points of the ball `‖ξ‖₁ ≤ b` such that every point of the ball is within `ℓ₁`-distance `η`
of some point of `N`. -/
theorem l1_ball_net {d : ℕ} (b η : ℝ) (hb : 0 ≤ b) (hη : 0 < η) :
    ∃ N : Finset (Fin d → ℝ), (∀ ξ ∈ N, l1 ξ ≤ b) ∧
      ∀ ξ : Fin d → ℝ, l1 ξ ≤ b → ∃ ξ' ∈ N, l1 (ξ - ξ') ≤ η := by sorry

end GMCPBandit.Regret

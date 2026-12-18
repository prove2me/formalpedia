-- Prove2me | Theorems.hex_b1.hex_be.Thm_ReputationExit_idsds_sandwich
-- name    : ReputationExit.idsds_sandwich
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:10:28.134841+00:00
-- url     : https://prove2.me/theorems/b1bebb54-d7ae-5463-9820-3b0313d9755b
-- title:
--   IDSDS sandwich: survivors attack where $\Phi(c,\cdot)>0$ and abstain where $\Phi(c,\cdot)<0$
-- statement:
--   Consider the regime-change global game of Section 5 at noise level $\varsigma>0$ satisfying Assumption 3, with a cost of failure $c>0$. Let $\hat\theta(k)$ be the critical state of the cutoff profile $\mathbf 1\{\cdot<k\}$, let $F_\theta(\cdot\mid x)$ be the posterior CDF, and let
--
--   $$
--   \Phi(c,y)=U\bigl(c,\mathbf 1\{\cdot<y\},y\bigr)
--   $$
--
--   be the gain from attacking of a dissident who observes exactly the cutoff signal $y$ while everybody else uses the cutoff $y$. Then every attack profile $\pi$ surviving iterated deletion of strictly dominated strategies satisfies the following.
--
--   1. (Lower sandwich.) Suppose attacking is dominant below $\ell_0$, i.e. $F_\theta(0\mid x)>\frac{c}{1+c}$ for $x<\ell_0$, and $\Phi(c,y)>0$ for all $y\in[\ell_0,\ell)$. Then $\pi(x)=1$ for every $x<\ell$.
--   2. (Upper sandwich.) Suppose abstaining is dominant from $u_0$ on, i.e. $F_\theta(1\mid x)<\frac{c}{1+c}$ for $x\ge u_0$, and $\Phi(c,y)<0$ for all $y\in(u,u_0]$. Then $\pi(x)=0$ for every $x>u$.
--
--   In particular, if both dominance regions exist and $\Phi(c,\cdot)$ is positive below $x^*$ and negative above $x^*$, then every strategy surviving IDSDS coincides with the cutoff strategy $\mathbf 1\{x<x^*\}$ except possibly at $x^*$. This is the iterated-dominance argument of Frankel, Morris and Pauzner (2003, Theorem 1) behind Proposition 5(1) (proof on p. 35 of the source). It isolates what remains for the uniqueness claim: dominance regions in the signal space and the single crossing of $\Phi(c,\cdot)$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Proof of Proposition 5, p. 35 (dominance regions and the uniqueness argument of Frankel, Morris and Pauzner 2003, Theorem 1; Φ(c,x) = U_i(c,x,x))

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

theorem idsds_sandwich (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς)
    {c : ℝ} (hc : 0 < c)
    (θh : ℝ → ℝ) (hθh : ∀ k θ, θ ≤ G.attackMass ς (RegimeGame.cutoff k).1 θ ↔ θ ≤ θh k) :
    (∀ ℓ0 ℓ : ℝ, (∀ x < ℓ0, c / (1 + c) < G.condCdfTheta ς x 0) →
      (∀ y, ℓ0 ≤ y → y < ℓ → 0 < G.gain ς c (RegimeGame.cutoff y).1 y) →
      ∀ π : AttackProfile, G.SurvivesIDSDS ς c π → ∀ x < ℓ, π.1 x = 1) ∧
    (∀ u0 u : ℝ, (∀ x, u0 ≤ x → G.condCdfTheta ς x 1 < c / (1 + c)) →
      (∀ y, u < y → y ≤ u0 → G.gain ς c (RegimeGame.cutoff y).1 y < 0) →
      ∀ π : AttackProfile, G.SurvivesIDSDS ς c π → ∀ x, u < x → π.1 x = 0) := by sorry

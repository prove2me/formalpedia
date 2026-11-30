-- Prove2me | Theorems.hex_8a.hex_0e.Thm_MetricTSPSublinear_guard_geometry
-- name    : MetricTSPSublinear.guard_geometry
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:09:14.294478+00:00
-- url     : https://prove2.me/theorems/8a0e687a-61e3-4093-88c2-0dbda8da73cd
-- title:
--   Claims 8.9, 8.12: guard-segment geometry
-- statement:
--   Two geometric steps about guard segments in Section 8 of Azarmehr–Behnezhad.
--
--   1. Proof of **Claim 8.12** (contracted cells): "if $q_v$ is within $C$-distance $\lambda r$ of an essential vertex, then it cannot be guarded: every port is at distance at least $\ell$ from that essential vertex, and $2\lambda r<\ell$."
--   2. Proof of **Claim 8.9** (undamaged regular cells): "$d_{C^*}(q_v,q_x)\le d_{T^*}(v,x)\le r$ … Thus, $q_v$ is at least $3r$ from either port of $P$, and hence $q_x$ lies inside."
--
--   **Setting and claim.**
--
--   1. In a (pseudo)metric space, let $e$ be an essential vertex, $p$ a port and $q$ a point. If
--   $$d(e,p)\ge\ell,\qquad d(q,e)\le\lambda r,\qquad 2\lambda r<\ell,$$
--   then $d(q,p)>\lambda r$. So $q$ lies in no guard segment, since guard segments consist of the points within $\lambda r$ of a port.
--   2. Parametrize the image of a regular cell $P$ in the aligned core $C^*$ as an interval $[p_1,p_2]$ of the real line, with ports $p_1,p_2$. Let $r\ge0$, and let $q_v$ satisfy $p_1+3r\le q_v\le p_2-3r$. If $|q_x-q_v|\le r$, then
--   $$p_1+2r\le q_x\le p_2-2r,$$
--   and in particular $q_x\in[p_1,p_2]$: the surviving hanging part attaches inside the image of $P$.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 8.1.2, proof of Claim 8.9 (p.28), and Section 8.2, proof of Claim 8.12 (pp.29-30)

import Mathlib

namespace MetricTSPSublinear

theorem guard_geometry {X : Type} [PseudoMetricSpace X] (r lam ℓ : ℝ) :
    (∀ (e p q : X), ℓ ≤ dist e p → dist q e ≤ lam * r → 2 * (lam * r) < ℓ → lam * r < dist q p) ∧
    (∀ (p1 p2 qv qx : ℝ), 0 ≤ r → p1 + 3 * r ≤ qv → qv ≤ p2 - 3 * r → |qx - qv| ≤ r →
      p1 + 2 * r ≤ qx ∧ qx ≤ p2 - 2 * r ∧ p1 ≤ qx ∧ qx ≤ p2) := by sorry

end MetricTSPSublinear

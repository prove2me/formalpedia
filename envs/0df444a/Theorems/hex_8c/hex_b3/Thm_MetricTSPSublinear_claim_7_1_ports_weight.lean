-- Prove2me | Theorems.hex_8c.hex_b3.Thm_MetricTSPSublinear_claim_7_1_ports_weight
-- name    : MetricTSPSublinear.claim_7_1_ports_weight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:44:01.060896+00:00
-- url     : https://prove2.me/theorems/8cb38e80-333c-5cdc-8dd8-42211e555a79
-- title:
--   Claim 7.1: port constraints and weight $A_P-\tau_P$ of the local tree
-- statement:
--   The port-constraint and weight parts of **Claim 7.1** of Azarmehr–Behnezhad: "The tree $t_P$ satisfies (9) and has weight $A_P-\tau_P$." The relevant text of the proof reads: "All ports have distance zero from $o_P$ … Every guarded vertex has distance zero to $o_P$ and hence to all ports. Every unguarded vertex $v$ has depth at most $\lambda r$, by (10). Hence, we have that $d_{t_P}(v,p)\le\lambda r<d_C(q_v,p)$. Finally, the shortening reduces the total segment weight by exactly $\sigma\sum_e y_e=\tau_P$. Therefore, $w(t_P)=A_P-\tau_P$."
--
--   **Setting** (as in the published `claim_7_1_domination`).
--
--   1. The contracted cell has finitely many edge segments, each of length $\sigma>0$; their total weight is $A_P=\sigma\cdot\#\{\text{segments}\}$.
--   2. $y$ is a fractional cover with values $0\le y_e\le1$, and $\tau_P=\sigma\sum_ey_e$.
--   3. After shortening, segment $e$ has weight $\sigma(1-y_e)$. All ports are joined to the root $o_P$ by zero-weight edges.
--   4. Each vertex $v$ has the list of segments on its path to the fragment root. Its distance in $t_P$ to any port $p$ is therefore $\sigma\sum_{e\text{ above }v}(1-y_e)$. A guarded vertex $v$ is joined to $o_P$ by a zero-weight edge, so its distance to the ports is $0$.
--   5. Constraint (10): every unguarded vertex has depth (number of segments times $\sigma$) at most $L=\lambda r$, and $L<d_C(q_v,p)$ for every port $p$. Core distances satisfy $d_C\ge0$.
--
--   **Claim.**
--
--   1. For every vertex $v$ and port $p$, $d_{t_P}(v,p)\le d_C(q_v,p)$, which is the port constraint of (9).
--   2. For unguarded $v$ the inequality is strict: $d_{t_P}(v,p)<d_C(q_v,p)$.
--   3. The weight of the shortened tree is
--   $$w(t_P)=\sum_e\sigma(1-y_e)=A_P-\tau_P.$$
--
--   Together with `claim_7_1_domination` (metric domination between fragments) and `claim_7_1_monotone_cover` (the normal form of the cover), this covers all of Claim 7.1.
--
--   **Formalization Note** Guardedness is a Boolean predicate, and the distance from $v$ to $p$ is written as an `if` on it.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 7.1.3, Claim 7.1, last two paragraphs of the proof (p.24)

import Mathlib

namespace MetricTSPSublinear

theorem claim_7_1_ports_weight {n : ℕ} {Seg Port : Type} [Fintype Seg] (σ L A τ : ℝ) (hσ : 0 < σ)
    (path : Fin n → List Seg) (y : Seg → ℝ) (guarded : Fin n → Bool)
    (dC : Fin n → Port → ℝ)
    (hy : ∀ e, 0 ≤ y e ∧ y e ≤ 1)
    (hdepth : ∀ v, guarded v = false → ((path v).length : ℝ) * σ ≤ L)
    (hport : ∀ v p, guarded v = false → L < dC v p)
    (hdC : ∀ v p, 0 ≤ dC v p)
    (hA : A = σ * (Fintype.card Seg : ℝ)) (hτ : τ = σ * ∑ e, y e) :
    (∀ v p, (if guarded v = true then 0 else σ * ((path v).map (fun e => 1 - y e)).sum) ≤ dC v p) ∧
    (∀ v p, guarded v = false → σ * ((path v).map (fun e => 1 - y e)).sum < dC v p) ∧
    ∑ e, σ * (1 - y e) = A - τ := by sorry

end MetricTSPSublinear

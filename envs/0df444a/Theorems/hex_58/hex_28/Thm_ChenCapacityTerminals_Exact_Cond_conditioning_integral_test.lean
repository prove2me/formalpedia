-- Prove2me | Theorems.hex_58.hex_28.Thm_ChenCapacityTerminals_Exact_Cond_conditioning_integral_test
-- name    : ChenCapacityTerminals.Exact.Cond.conditioning_integral_test
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:15:53.980147+00:00
-- url     : https://prove2.me/theorems/58285bc1-4888-5ea8-a0c9-8df8e8441ae4
-- title:
--   Integral conditioning test: $f_D(X)\ge(P/Q)\,b(X)$ for all nonroot $X$ iff an integral flow in $Q\cdot c$ delivers $P\,b(v)$
-- statement:
--   This is the integral form of the conditioning test used in Section 4: "The thresholds $U$ and original capacities are integral. To test conditioning, clear the single polynomially bounded denominator of $\eta_d$. No subsequent batch uses the test flow's residual capacities."
--
--   Let $D$ be a finite directed network with root $q$, **integer** capacities $c\ge0$, and at most one arc per ordered pair. Let $b(v)\in\mathbb N$ be integer masses and $\eta=P/Q$ a nonnegative rational rate with $Q>0$. Write $f_D(X)$ for the capacity of the arcs entering $X$. The following are equivalent.
--   1. **Conditioning (3) at rate $P/Q$.** For every set $X$ of nonroots,
--   $$\frac PQ\,b(X)\ \le\ f_D(X) .$$
--   2. **One integral test flow.** After multiplying all capacities by $Q$, there is an **integer-valued** flow $g$ with $0\le g\le Q\,c$ on the arcs whose net inflow at every nonroot $v$ is exactly $P\,b(v)$.
--
--   Hence the conditioning hypothesis can be tested by one integral maximum flow on a network with integer data.
--
--   **Formalization Note.** Networks and flows are those of `FlowsNetworks.MaxFlow`, with $f_D(X)$ = `arcSum G G.cap Xᶜ X` and net inflow $-\mathrm{netFlowOut}$. The scaled capacities are stated directly as the bound $g\le Q\,c$ on the original arcs.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4, after the proof of Theorem 1.1: 'The thresholds U and original capacities are integral. To test conditioning, clear the single polynomially bounded denominator of eta_d.' together with the test after Corollary 4.1.

import Definitions.hex_93.hex_0f.Def_FlowsNetworks_MaxFlow_Network

open Finset FlowsNetworks.MaxFlow

namespace ChenCapacityTerminals.Exact.Cond

theorem conditioning_integral_test {N : Type} [Fintype N] [DecidableEq N] (G : Network N) (q : N)
    (hcapZ : ∀ p ∈ G.arcs, ∃ z : ℤ, G.cap p.1 p.2 = z) (b : N → ℕ) (P Q : ℕ) (hQ : 0 < Q) :
    -- conditioning at the rational rate η = P / Q ...
    (∀ X : Finset N, q ∉ X → (P / Q : ℝ) * (X.sum fun v => (b v : ℝ)) ≤ arcSum G G.cap Xᶜ X) ↔
    -- ... iff, after scaling capacities by the denominator Q, one integral flow from the root
    -- delivers P b(v) to every nonroot v
    ∃ g : N → N → ℝ, SupportedOnArcs G g ∧
      (∀ p ∈ G.arcs, 0 ≤ g p.1 p.2 ∧ g p.1 p.2 ≤ Q * G.cap p.1 p.2) ∧
      (∀ v, v ≠ q → -netFlowOut G g v = P * b v) ∧
      ∀ p ∈ G.arcs, ∃ z : ℤ, g p.1 p.2 = z := by sorry

end ChenCapacityTerminals.Exact.Cond

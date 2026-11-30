-- Prove2me | Theorems.hex_53.hex_9b.Thm_ChenCapacityTerminals_Exact_Cert_flow_certificate_exists
-- name    : ChenCapacityTerminals.Exact.Cert.flow_certificate_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:16:08.11013+00:00
-- url     : https://prove2.me/theorems/539b27a9-6716-50ac-b24e-8474fd5bef48
-- title:
--   Corollary 2.4: the sources $P\cup\{r\}$ can jointly deliver $Lb(v)/(C_dt)$ to every remaining vertex
-- statement:
--   This is Corollary 2.4 (an independently checkable flow certificate) in full: "When $0<L\le\lambda$, the vertices of $P\cup\{r\}$ can jointly deliver $Lb(v)/(C_dt)$ units to every remaining vertex. *Proof.* Identify these sources. Give each remaining vertex an arc to a new sink of capacity $Lb(v)/(C_dt)$. Failure to saturate all these arcs is equivalent by max-flow/min-cut to a set $X$ disjoint from the sources with $f(X)<Lb(X)/(C_dt)$, contradicting (2)."
--
--   Let $G$ be a finite directed network with nonnegative capacities $c$ and at most one arc per ordered pair, as after the preprocessing of Section 2. Let $\mathrm{Src}=P\cup\{r\}$ be the source set, $b\ge0$ integer masses, $L>0$ and $C_dt>0$. Write $f(X)$ for the capacity of the arcs entering $X$. Assume inequality (2) of Theorem 2.1:
--   $$L\,b(X)\le C_dt\,f(X)\qquad\text{for every }X\text{ disjoint from }\mathrm{Src}.$$
--   Then there is a flow $g$ on the arcs of $G$ with
--   $$0\le g\le c,$$
--   whose net inflow at every remaining vertex $v\notin\mathrm{Src}$ is exactly
--   $$\sum_{u}g(u,v)-\sum_{u}g(v,u)=\frac{L\,b(v)}{C_dt}.$$
--   That is, the sources jointly deliver $Lb(v)/(C_dt)$ units to every remaining vertex. The net balance at the sources is unconstrained.
--
--   **Formalization Note.** Networks, flows and cuts are those of `FlowsNetworks.MaxFlow` (Ford–Fulkerson). The net inflow is written $-\mathrm{netFlowOut}$, and $f(X)$ is `arcSum G G.cap Xᶜ X`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 2, Corollary 2.4 (An independently checkable flow certificate) and its proof; inequality (2) of Theorem 2.1.

import Definitions.hex_93.hex_0f.Def_FlowsNetworks_MaxFlow_Network

open Finset FlowsNetworks.MaxFlow

namespace ChenCapacityTerminals.Exact.Cert

theorem flow_certificate_exists {N : Type} [Fintype N] [DecidableEq N] (G : Network N) (Src : Finset N)
    (b : N → ℕ) (L Cd t : ℝ) (hL : 0 < L) (hCt : 0 < Cd * t)
    -- inequality (2): every set X avoiding the terminals and the root satisfies L b(X) ≤ Cd t f(X)
    (h2 : ∀ X : Finset N, Disjoint X Src →
      L * (X.sum fun v => (b v : ℝ)) ≤ Cd * t * arcSum G G.cap Xᶜ X) :
    -- then the sources P ∪ {r} can jointly deliver L b(v) / (Cd t) units to every remaining vertex
    ∃ g : N → N → ℝ, SupportedOnArcs G g ∧
      (∀ p ∈ G.arcs, 0 ≤ g p.1 p.2 ∧ g p.1 p.2 ≤ G.cap p.1 p.2) ∧
      ∀ v, v ∉ Src → -netFlowOut G g v = L * b v / (Cd * t) := by sorry

end ChenCapacityTerminals.Exact.Cert

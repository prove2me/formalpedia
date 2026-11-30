-- Prove2me | Theorems.hex_c3.hex_ef.Thm_ChenCapacityTerminals_Exact_Cert_flow_certificate_integral
-- name    : ChenCapacityTerminals.Exact.Cert.flow_certificate_integral
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:24:21.349405+00:00
-- url     : https://prove2.me/theorems/c3ef8cb9-2219-5d0c-959e-c83e92964b31
-- title:
--   Corollary 2.4 with one common denominator: (2) holds iff an integral flow in $QK\cdot c$ delivers $P\,b(v)$
-- statement:
--   This is the last sentence of the proof of Corollary 2.4 ("An independently checkable flow certificate"): "This test uses one polynomial common denominator." It states the certificate of Corollary 2.4 with that denominator cleared, as an integral flow.
--
--   Let $G$ be a finite directed network with **integer** capacities $c\ge0$ and at most one arc per ordered pair, and let $\mathrm{Src}$ be the source set (in Corollary 2.4, $P\cup\{r\}$). Let $b(v)\in\mathbb N$ be integer masses. Let $L=P/Q$ with $Q>0$ be the rational scale, and let $K=C_dt>0$ be the integer coefficient. Write $f(X)$ for the capacity of the arcs entering $X$. The following are equivalent.
--   1. **Inequality (2).** For every set $X$ disjoint from the sources,
--   $$L\,b(X)\ \le\ K\,f(X) .$$
--   2. **Integral certificate.** After multiplying all capacities by the common denominator $QK$, there is an **integer-valued** flow $g$ with $0\le g\le QK\,c$ on the arcs whose net inflow at every vertex $v\notin\mathrm{Src}$ is exactly $P\,b(v)$. Equivalently, the sources jointly deliver $L\,b(v)/(C_dt)$ to every remaining vertex in the original units.
--
--   **Formalization Note.** Networks and flows are those of `FlowsNetworks.MaxFlow`, with $f(X)$ = `arcSum G G.cap Xᶜ X` and net inflow $-\mathrm{netFlowOut}$. The scaled capacities appear as the bound $g\le (QK)\,c$ on the original arcs.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 2, Corollary 2.4 and its proof: 'Failure to saturate all these arcs is equivalent by max-flow/min-cut to a set X disjoint from the sources with f(X) < Lb(X)/(C_d t), contradicting (2). This test uses one polynomial common denominator.'

import Definitions.hex_93.hex_0f.Def_FlowsNetworks_MaxFlow_Network

open Finset FlowsNetworks.MaxFlow

namespace ChenCapacityTerminals.Exact.Cert

theorem flow_certificate_integral {N : Type} [Fintype N] [DecidableEq N] (G : Network N) (Src : Finset N)
    (hcapZ : ∀ p ∈ G.arcs, ∃ z : ℤ, G.cap p.1 p.2 = z) (b : N → ℕ) (P Q K : ℕ)
    (hQ : 0 < Q) (hK : 0 < K) :
    -- inequality (2) with L = P / Q and integer coefficient C_d t = K, for every set avoiding Src ...
    (∀ X : Finset N, Disjoint X Src →
      (P / Q : ℝ) * (X.sum fun v => (b v : ℝ)) ≤ K * arcSum G G.cap Xᶜ X) ↔
    -- ... iff with the common denominator Q K cleared, one integral flow from the sources
    -- delivers P b(v) to every remaining vertex v
    ∃ g : N → N → ℝ, SupportedOnArcs G g ∧
      (∀ p ∈ G.arcs, 0 ≤ g p.1 p.2 ∧ g p.1 p.2 ≤ (Q * K : ℕ) * G.cap p.1 p.2) ∧
      (∀ v, v ∉ Src → -netFlowOut G g v = P * b v) ∧
      ∀ p ∈ G.arcs, ∃ z : ℤ, g p.1 p.2 = z := by sorry

end ChenCapacityTerminals.Exact.Cert

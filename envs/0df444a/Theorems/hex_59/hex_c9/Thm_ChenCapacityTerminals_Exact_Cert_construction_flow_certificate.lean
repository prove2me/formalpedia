-- Prove2me | Theorems.hex_59.hex_c9.Thm_ChenCapacityTerminals_Exact_Cert_construction_flow_certificate
-- name    : ChenCapacityTerminals.Exact.Cert.construction_flow_certificate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:52:37.639469+00:00
-- url     : https://prove2.me/theorems/59c91471-2f3e-57a8-8b4a-5472ce863fe9
-- title:
--   Corollary 2.4 for the construction: $P\cup\{r\}$ jointly deliver $Lb(v)/(C_dt)$ to every remaining vertex
-- statement:
--   This is Corollary 2.4 ("An independently checkable flow certificate") for the actual terminal construction of Theorem 2.1: "When $0<L\le\lambda$, the vertices of $P\cup\{r\}$ can jointly deliver $Lb(v)/(C_dt)$ units to every remaining vertex."
--
--   Let $G$ be a prepared rooted network with root $r$ on $n$ vertices, and let $1\le d\le n$, $t\ge1$ and rational $L>0$. Suppose $L$ is a lower bound for every rooted cut ($L\le\lambda$). Let $c$ be a legal construction with parameters $(d,L,b,t)$, put $\tau=L/(4d)$, and let $P$ be its terminal set. Write $C_d=4d(3+\lceil\log_2n\rceil)$ and $c(u,v)$ for the total capacity of the arcs from $u$ to $v$. Then there is a flow $g\ge0$ on ordered pairs with $g(u,v)\le c(u,v)$ such that every vertex $v\notin P\cup\{r\}$ receives net inflow
--
--   $$
--   \sum_{u\in V}g(u,v)-\sum_{w\in V}g(v,w)\;=\;\frac{L\,b(v)}{C_d\,t}.
--   $$
--
--   Equivalently, after identifying the sources $P\cup\{r\}$ and attaching a sink arc of capacity $Lb(v)/(C_dt)$ to each remaining vertex, a maximum flow saturates all sink arcs. This flow is an independently checkable certificate of inequality (2).
--
--   **Formalization Note.** The network is the mission's `Network`. The capacity of a pair is `weight G {u} {v}`, $C_d$ is `terminalCoefficient n d`, and $P$ is `c.terminals G r (L/(4d)) b t`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 2, Corollary 2.4 (An independently checkable flow certificate) and its proof, applied to the construction of Theorem 2.1 with inequality (2).

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

namespace ChenCapacityTerminals.Exact.Cert

theorem construction_flow_certificate (G : Network) (r d : ℕ) (L : ℚ) (b : ℕ → ℕ) (t : ℕ) (c : Construction)
    (hG : Prepared G r) (hd : 1 ≤ d) (hdn : d ≤ G.vertices.card) (hL : 0 < L) (ht : 1 ≤ t)
    (hc : LegalConstruction G r d L b t c) (hlower : RootLowerBound G r L) :
    -- a flow on ordered vertex pairs, bounded by the coalesced capacity of each pair ...
    ∃ g : ℕ → ℕ → ℝ, (∀ u v, 0 ≤ g u v ∧ g u v ≤ weight G {u} {v}) ∧
      -- ... with which P ∪ {r} jointly deliver L b(v) / (C_d t) to every remaining vertex v
      ∀ v ∈ G.vertices \ (c.terminals G r ((L : ℝ) / (4 * d)) b t ∪ {r}),
        (G.vertices.sum fun u => g u v) - (G.vertices.sum fun w => g v w) =
          (L : ℝ) * b v / ((terminalCoefficient G.vertices.card d : ℝ) * t) := by sorry

end ChenCapacityTerminals.Exact.Cert

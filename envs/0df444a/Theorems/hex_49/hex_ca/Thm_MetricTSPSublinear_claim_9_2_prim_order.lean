-- Prove2me | Theorems.hex_49.hex_ca.Thm_MetricTSPSublinear_claim_9_2_prim_order
-- name    : MetricTSPSublinear.claim_9_2_prim_order
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:56:04.461021+00:00
-- url     : https://prove2.me/theorems/49ca5fd9-c797-4298-b521-c49b07183697
-- title:
--   Claim 9.2: long Prim runs avoid $R$ on an $R$-independent prefix
-- statement:
--   The key observation in the proof of **Claim 9.2** of Azarmehr–Behnezhad: the path from $v$ to its root in $F_{\mathrm{root}}$ is found by Prim's algorithm. The number of rounds Prim needs is governed by the order in which *unconstrained* Prim discovers vertices, and that order does not depend on $S_{\mathrm{root}}$.
--
--   **Setting.** Let $d$ be a weight function on $n$ points. Prim's algorithm from a vertex $v$ repeatedly adds the lightest edge leaving the current vertex set, ties broken by a fixed edge order (the Kruskal key). Run it with a stopping set $R\neq\emptyset$: it halts as soon as the current set meets $R$. Write $P_R(v)$ for the list of edges it adds. Write $V_m(v)$ for the set consisting of $v$ and the first $m$ vertices discovered by Prim from $v$ without a stopping set ($R=\emptyset$).
--
--   **Claim.** If Prim from $v$ with stopping set $R$ runs for more than $m$ rounds, i.e. $m<|P_R(v)|$, then
--   $$
--   V_m(v)\cap R=\emptyset\qquad\text{and}\qquad|V_m(v)|=m+1.
--   $$
--   In other words, the first $m+1$ vertices of the $R$-independent Prim order all avoid $R$.
--
--   **Role.** The order $V_0(v)\subseteq V_1(v)\subseteq\cdots$ is independent of $S_{\mathrm{root}}$. Since $S_{\mathrm{root}}$ contains a uniform sample $S_0$ of size $n^{1-a_0}$, some vertex of $S_{\mathrm{root}}$ appears among the first $\tilde O(n^{a_0})$ vertices with high probability. By the claim, Prim then stops within $\tilde O(n^{a_0})$ rounds, giving the query bound $\tilde O(n^{1+a_0})$ of Claim 9.2.
--
--   **Formalization Note** `RootedKruskal.primPairs`, `primPath` and `vset` are from the published definition `MetricTSPSublinear_rootedKruskal`; $V_m(v)$ is `vset v (primPairs d ∅ v m)`.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 9.1, proof of Claim 9.2 (p.35): 'Note that this ordering is independent of S_root'

import Mathlib
import Definitions.hex_62.hex_cd.Def_MetricTSPSublinear_rootedKruskal

open scoped Classical

namespace MetricTSPSublinear

theorem claim_9_2_prim_order {n : ℕ} (d : Fin n → Fin n → ℝ) (R : Finset (Fin n)) (hR : R.Nonempty) (v : Fin n) (m : ℕ)
    (h : m < (RootedKruskal.primPath d R v).length) :
    Disjoint (RootedKruskal.vset v (RootedKruskal.primPairs d ∅ v m)) R ∧
      (RootedKruskal.vset v (RootedKruskal.primPairs d ∅ v m)).card = m + 1 := by sorry

end MetricTSPSublinear

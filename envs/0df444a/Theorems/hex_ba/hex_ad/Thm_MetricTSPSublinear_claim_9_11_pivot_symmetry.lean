-- Prove2me | Theorems.hex_ba.hex_ad.Thm_MetricTSPSublinear_claim_9_11_pivot_symmetry
-- name    : MetricTSPSublinear.claim_9_11_pivot_symmetry
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:04:59.280578+00:00
-- url     : https://prove2.me/theorems/baad3017-3423-49cf-b068-8ffed0eb7c40
-- title:
--   Claim 9.11: pivot symmetry, $\sum_v|N_R(v)\setminus W|\le\sum_v|N_R(v)\cap W|$
-- statement:
--   The double-counting behind the symmetry argument in the proof of **Claim 9.11** of Azarmehr–Behnezhad: "it suffices to show that $\mathbb E[y]\le\mathbb E[x]$. At each peeling attempt, every remaining vertex has the same probability of being selected as a pivot. Therefore, each remaining edge with exactly one endpoint in $W$ contributes equally to the expected increases of $x$ and $y$. Edges with both endpoints in $W$ contribute only to the expected increase of $x$. There are no edges with both endpoints outside $W$, since $W$ is a vertex cover."
--
--   Here $x=|N(I)\cap W|$ and $y=|N(I)\setminus W|$. When a uniformly random remaining vertex $v$ is accepted as a pivot, its remaining neighbours join $N(I)$. So the expected increases of $x$ and $y$ are proportional to the two sums below.
--
--   **Setting.** $G$ is a finite simple graph on $V$, $W\subseteq V$ is a vertex cover (every edge has an endpoint in $W$), and $R\subseteq V$ is the set of remaining vertices. For $v\in R$, write $N_R(v)=\{u\in R:u\sim v\}$.
--
--   **Claim.**
--   $$\sum_{v\in R}\bigl|N_R(v)\setminus W\bigr|\ \le\ \sum_{v\in R}\bigl|N_R(v)\cap W\bigr| .$$
--
--   Dividing by $|R|$ gives, for one peeling attempt, expected increase of $y$ at most the expected increase of $x$. Summing over attempts gives $\mathbb E[y]\le\mathbb E[x]$.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 9.2.2, proof of Claim 9.11, last paragraph (p.42)

import Mathlib

namespace MetricTSPSublinear

theorem claim_9_11_pivot_symmetry {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W R : Finset V) (hW : ∀ u v, G.Adj u v → u ∈ W ∨ v ∈ W) :
    ∑ v ∈ R, (R.filter (fun u => G.Adj v u ∧ u ∉ W)).card ≤
      ∑ v ∈ R, (R.filter (fun u => G.Adj v u ∧ u ∈ W)).card := by sorry

end MetricTSPSublinear

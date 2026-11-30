-- Prove2me | Theorems.hex_7a.hex_77.Thm_MetricTSPSublinear_claim_9_11_peeling
-- name    : MetricTSPSublinear.claim_9_11_peeling
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:35:13.720634+00:00
-- url     : https://prove2.me/theorems/7a77f68a-133e-4083-9c21-bf3e3252fbf3
-- title:
--   Claim 9.11 (peeling core): $\mu(G)\le\mathbb E[|N(I)|+\mu(G\setminus X)]$, $\mathbb E[|N(I)|+2\mu(G\setminus X)]\le 2\mu(G)$
-- statement:
--   The peeling bounds behind inequality (15) in the proof of **Claim 9.11** of Azarmehr–Behnezhad, without the sampling errors.
--
--   Let $G$ be a bipartite graph on the vertex set $W=\{0,1\}\times V$, every edge joining the side $\{0\}\times V$ to the side $\{1\}\times V$ (in the paper, $G$ is a bipartite double cover). Write $\mu(\cdot)$ for the maximum matching size. The *peeling process* makes $T$ attempts. Attempt $k$ receives a vertex $u_k\in W$. It keeps a removed set $X$, a set $I$ of pivots, and the set $N(I)$ of removed neighbours of pivots, all initially empty. If $u_k\notin X$, then $u_k$ becomes a pivot: it is added to $I$, its neighbours not yet in $X$ are added to $N(I)$, and $u_k$ together with all its neighbours is added to $X$. Otherwise nothing happens.
--
--   When the attempts $u_1,\dots,u_T$ are independent and uniform on $W$,
--   $$\mu(G)\;\le\;\mathbb E\big[\,|N(I)|+\mu(G\setminus X)\,\big]\qquad\text{and}\qquad \mathbb E\big[\,|N(I)|+2\,\mu(G\setminus X)\,\big]\;\le\;2\,\mu(G).$$
--
--   These two bounds are the combinatorial core of inequality (15) in the proof of Claim 9.11. With $H=G\setminus X$, they show that the quantity $Z=|N(I)|+2\hat\mu_H$ estimated by the algorithm lies between $\mu(G)$ and $2\mu(G)$ in expectation, up to the sampling and RGMM errors that the paper adds separately. The lower bound holds for every outcome; the upper bound uses a minimum vertex cover of size $\mu(G)$ (König's theorem).
--
--   **Formalization Note** The expectation over uniform attempts is written as a sum over all $|W|^T$ tuples $(u_1,\dots,u_T)$, multiplied out. The process is `MTSPPEEL.run` from the published definition module `MTSPR_MATH3`, and $G\setminus X$ deletes all edges meeting $X$ (`MTSPPL.delVerts`).
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 9.2, pp.41-42, proof of Claim 9.11, inequality (15) and the argument E[y] <= E[x]

import Mathlib
import Definitions.hex_99.hex_35.Def_MTSPR_MATH3

namespace MetricTSPSublinear

theorem claim_9_11_peeling {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph (Bool × V)) [DecidableRel H.Adj] (hH : ∀ a u b v, H.Adj (a, u) (b, v) → a ≠ b) (T : ℕ) :
    Fintype.card (Bool × V) ^ T * GraphMatching.matchingNumber H ≤
        ∑ f : Fin T → Bool × V, ((MTSPPEEL.run H T f).NI.card +
          GraphMatching.matchingNumber (MTSPPL.delVerts H (MTSPPEEL.run H T f).X)) ∧
      ∑ f : Fin T → Bool × V, ((MTSPPEEL.run H T f).NI.card +
          2 * GraphMatching.matchingNumber (MTSPPL.delVerts H (MTSPPEEL.run H T f).X)) ≤
        Fintype.card (Bool × V) ^ T * (2 * GraphMatching.matchingNumber H) := by sorry

end MetricTSPSublinear

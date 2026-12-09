-- Prove2me | Theorems.hex_97.hex_9b.Thm_FMS1_StepBridge_pathAround
-- name    : FMS1.StepBridge.pathAround
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:37:20.195475+00:00
-- url     : https://prove2.me/theorems/979b1458-fa95-55b9-80b9-d8a99c42aa40
-- title:
--   Going around a $k$-cycle that contains a single new edge yields a $k$-vertex path in the old graph
-- statement:
--   Let $k\ge 3$, let $V$ be any type of vertices, and let $G$ and $G'$ be simple graphs on $V$. Let $c:\mathbb N\to V$ be a sequence of vertices such that:
--
--   1. $c$ is injective on $\{0,1,\dots,k-1\}$: if $i,j<k$ and $c_i=c_j$ then $i=j$;
--   2. $c_0,c_1,\dots,c_{k-1}$ go around a $k$-cycle in $G'$: whenever $i,j<k$ are adjacent in the cycle on $\{0,\dots,k-1\}$ (that is, $j=i+1$, or $i=j+1$, or $\{i,j\}=\{0,k-1\}$), the vertices $c_i$ and $c_j$ are adjacent in $G'$.
--
--   Let $a,b<k$ be consecutive indices on this cycle in the sense that either $b=a+1$, or $b=0$ and $a=k-1$. Assume finally that every edge of $G'$ that is not an edge of $G$ is the pair $\{c_a,c_b\}$: whenever $u,v$ are adjacent in $G'$ but not in $G$, then $(u,v)=(c_a,c_b)$ or $(u,v)=(c_b,c_a)$. Then $G$ contains a simple path on exactly $k$ vertices (with $k-1$ edges and no repeated vertex; `Cycbp.HasKPath`) from $c_b$ to $c_a$:
--
--   $$
--   \exists\ \text{a path } c_b=w_1,w_2,\dots,w_k=c_a \text{ in } G .
--   $$
--
--   This is a support lemma for identifying the paper's copy-counting step of the $C_k$-process with the path-based step used in the Lean proof: it turns a copy of $C_k$ that uses the newly added edge into the $k$-vertex path obtained by walking once around the cycle from $c_b$ to $c_a$. That identification is used to transfer the bounds on running times to $M_{C_k}(n)$ in the proof of Theorem 1.2.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_2b.hex_10.Def_FMS1_StepBridge
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

namespace FMS1

open SimpleGraph

namespace StepBridge

variable {V : Type*}

theorem pathAround {k : ℕ} (hk : 3 ≤ k) {G G' : SimpleGraph V} (c : ℕ → V)
    (hinj : ∀ i j, i < k → j < k → c i = c j → i = j)
    (hadj : ∀ i j, i < k → j < k → CAdj k i j → G'.Adj (c i) (c j)) {a b : ℕ} (ha : a < k)
    (hb : b < k) (hab : b = a + 1 ∨ (b = 0 ∧ a + 1 = k))
    (hnew : ∀ u v, G'.Adj u v → ¬ G.Adj u v → (u = c a ∧ v = c b) ∨ (u = c b ∧ v = c a)) :
    Cycbp.HasKPath G k (c b) (c a) := by sorry

variable [Fintype V] {W : Type*}

end StepBridge

open StepBridge

end FMS1

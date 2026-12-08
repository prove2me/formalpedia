-- Prove2me | Theorems.hex_ab.hex_82.Thm_TCS500_Atlas_TCS7219
-- name    : TCS500.Atlas.TCS7219
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:49:55.177506+00:00
-- url     : https://prove2.me/theorems/ab827ed4-e1bd-5610-8f2e-3b007c8a0bf5
-- title:
--   Aanderaa–Karp–Rosenberg conjecture (TCS-7219)
-- statement:
--   For every integer $n\ge 2$ and every nonconstant function f from the simple undirected graphs on $[n]$ to $\{0,1\}$ that is invariant under every permutation of $[n]$ and monotone under adding edges, is $D(f)=n(n- 1)/2$, where $D(f)$ is its deterministic worst-case adjacency-query complexity?
--
--   Write $[n]=\{1,\ldots ,n\}$ and $U_{n}=\{\{i,j\}:1\le i<j\le n\}$. A graph is an arbitrary edge set $E\subseteq U_{n}$, with no loops, parallel edges or input promises. Nonconstant means that f takes both values 0 and 1. Monotonicity means $E\subseteq F$ implies $f(E)\le f(F)$. Invariance means $f(\pi (E))=f(E)$ for every permutation $\pi$ of $[n]$, where $\pi (E)=\{\{\pi (i),\pi (j)\}:\{i,j\}\in E\}$. A deterministic query algorithm is a finite rooted binary decision tree. Each internal node names an unordered pair in $U_{n}$ and its two outgoing edges correspond to the answer 0 or 1 for absence or presence of that pair; each leaf carries an output bit. Following the answers supplied by E must end with output $f(E)$ for every $E\subseteq U_{n}$. The cost on E is the number of internal nodes visited, and $D(f)$ is the minimum, over all such correct trees, of the maximum cost over E. Repeated queries can be omitted. The tree may depend arbitrarily on n and f; f is the fixed task, not an additional unknown input. Only queries count: computation, storage and the size of the tree are unrestricted, and no uniform procedure for constructing trees across n or f is required. The model is deterministic and exact, with no probability distribution over inputs. Reading every pair gives $D(f)\le |U_{n}|$.
--
--   Prove $D(f)=|U_{n}|$ for every n and f satisfying the stated conditions, or refute this universal claim. A finite refutation consists of one n, a completely specified invariant nonconstant monotone f, and a correct decision tree whose depth is at most $|U_{n}|- 1$. A lower bound only up to a constant factor, or a theorem restricted to particular properties or vertex counts, does not settle the full claim.
-- source:
--   TCS-7219, Aanderaa–Karp–Rosenberg conjecture, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7219. Jeff Kahn; Michael Saks; Dean Sturtevant A topological approach to evasiveness, Combinatorica 4(4), pp. 297–306; introduction, Conjecture 2 and Theorem 1. Read the author-uploaded journal text on ResearchGate; its surrounding conference metadata describes the earlier FOCS version. https://doi.org/10.1007/BF02579140. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Cube.lean (Atlas500.GroupC.TCS7219).

import Definitions.hex_30.hex_ef.Def_TCS500_C_Machines

theorem TCS500.Atlas.TCS7219 :
    Atlas500.GroupC.TCS7219 := by sorry

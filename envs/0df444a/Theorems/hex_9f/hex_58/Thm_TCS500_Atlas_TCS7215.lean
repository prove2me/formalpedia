-- Prove2me | Theorems.hex_9f.hex_58.Thm_TCS500_Atlas_TCS7215
-- name    : TCS500.Atlas.TCS7215
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:52:32.108594+00:00
-- url     : https://prove2.me/theorems/9f58ea8e-264d-593c-88f2-1a23b6626450
-- title:
--   Computability of graph Shannon capacity (TCS-7215)
-- statement:
--   Does there exist one deterministic Turing machine A such that, for every finite simple undirected graph G and every integer $k\ge 1, A$ on input $(G,k)$ halts and outputs integers a and $b>0$ with $|a/b- \Theta (G)|\le 2^{- k}$? No bound on running time is imposed.
--
--   Encode G with vertices $\{1,\ldots ,n\}, n\ge 0$, by n and its symmetric zero-diagonal $n\times n$ binary adjacency matrix; encode k, a and b as signed or unsigned binary integers as appropriate. For $m\ge 1$, the strong power $G^{\boxtimes m}$ has vertex set $\{1,\ldots ,n\}^{m}$. Distinct tuples x,y are adjacent exactly when, for every coordinate j, either $x_{j}=y_{j}$ or $\{x_{j},y_{j}\}$ is an edge of G. An independent set contains no adjacent pair; $\alpha (H)$ is its maximum cardinality, with $\alpha$ of the graph with no vertices equal to zero. Define $\Theta(G)=\sup_{m\ge1}\alpha(G^{\boxtimes m})^{1/m}$. For nonempty G the supremum equals the limit as $m\to \infty$, and $1\le \Theta (G)\le n$; set $\Theta (G)=0$ when $n=0$. The desired output approximates $\Theta$ itself, not its logarithm. The same machine must work for all graphs and precision requests, with no oracle or graph-dependent advice. It may use arbitrarily much finite time and memory on each input.
--
--   A positive answer supplies a single algorithm and proves termination and the stated absolute-error bound for every valid graph and precision. A negative answer proves that no such uniform algorithm exists. Hardness of exact independent-set computation, failure of a particular approximation scheme, or failure of any finite power to attain the limit does not by itself answer this computability question.
-- source:
--   TCS-7215, Computability of graph Shannon capacity, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7215. Noga Alon; Eyal Lubetzky The Shannon capacity of a graph and the independence numbers of its powers, IEEE Transactions on Information Theory 52(5), 2172–2176 (2006). Read the authors’ 15 June 2005 manuscript at https://web.math.princeton.edu/~nalon/PDFS/eyall.pdf: Introduction and Theorems 1–2, plus §4. A bound on fixed finite prefixes is not a proof of noncomputability. https://doi.org/10.1109/tit.2006.872856. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/GraphTargets.lean (TCS500.Full.D.shannonComputable).

import Definitions.hex_56.hex_7b.Def_TCS500_D_Graphs

theorem TCS500.Atlas.TCS7215 :
    TCS500.Full.D.shannonComputable := by sorry

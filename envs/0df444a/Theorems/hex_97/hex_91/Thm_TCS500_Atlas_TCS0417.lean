-- Prove2me | Theorems.hex_97.hex_91.Thm_TCS500_Atlas_TCS0417
-- name    : TCS500.Atlas.TCS0417
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:52:03.046583+00:00
-- url     : https://prove2.me/theorems/97910614-0b38-5a0a-8bee-c2bc36bec933
-- title:
--   Near-quadratic Voronoi complexity of lines in three dimensions (TCS-0417)
-- statement:
--   For every real $\varepsilon>0$, does there exist a real $C_\varepsilon>0$ such that every regular Euclidean Voronoi diagram of $n\ge2$ distinct affine lines in $\mathbb R^3$, under the exact stratum convention below, has total complexity at most $C_\varepsilon n^{2+\varepsilon}$?
--
--   A line is the set $\ell_i=\{p_i+tv_i:t\in\mathbb R\}$, where $p_i,v_i\in\mathbb R^3$ and $v_i\ne0$. Distances are ordinary Euclidean point-to-line distances. For every nonempty $I\subseteq\{1,\ldots,n\}$, define $V_I$ to be the set of points whose set of nearest lines is exactly $\{\ell_i:i\in I\}$. Regular means that $V_I$ is empty for $|I|>4$, and for $1\le|I|\le4$ each nonempty $V_I$ is a smooth embedded manifold of dimension $4-|I|$. The cells counted are the connected components of every nonempty $V_I$, including unbounded components and zero-dimensional components. Let $b_0(V_I)$ be the number of such components, with $b_0(\varnothing)=0$; total complexity is $\sum_{\varnothing\ne I\subseteq[n]}b_0(V_I)$. These semialgebraic sets have finitely many connected components. The statement is an extremal mathematical bound; no bit encoding or construction algorithm for real coordinates is required. The constants depend only on $\varepsilon$, not on the lines or their coordinates.
--
--   Give a complete Lean-checked proof of the stated bound for every $\varepsilon>0$ on all diagrams in the defined regular class, or prove its logical negation in Lean: some $\varepsilon_0>0$ has unbounded total complexity divided by $n^{2+\varepsilon_0}$ over that class. The count must include connected components in all four dimensions, including unbounded ones. A bound only for four sites, one ruled-surface family, vertices alone, or a different metric does not establish the full statement.
-- source:
--   TCS-0417, Near-quadratic Voronoi complexity of lines in three dimensions, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-0417. The Open Problems Project The Open Problems Project: Voronoi Diagram of Lines in 3D, Problem 3, statement, conjecture and references to Sharir. https://topp.openproblem.net/p3. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Continuous.lean (Atlas500.B.tcs0417).

import Definitions.hex_d0.hex_5e.Def_TCS500_B_Arithmetic

theorem TCS500.Atlas.TCS0417 :
    Atlas500.B.tcs0417 := by sorry

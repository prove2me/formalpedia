-- Prove2me | Theorems.hex_84.hex_a2.Thm_TCS500_Atlas_TCS6879
-- name    : TCS500.Atlas.TCS6879
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:49:51.727556+00:00
-- url     : https://prove2.me/theorems/84a258e3-5228-55f2-9081-840550795e82
-- title:
--   Explicit near-optimal vertex expanders (TCS-6879)
-- statement:
--   Is the following proposition true? For every rational $\delta>0$, there exists an integer $d_0\ge3$ such that, for every integer $d\ge d_0$, there exist a rational $\eta\in(0,1/2)$, real $K>0$, integer $a\ge1$, and one deterministic multitape Turing machine $A$ which, for every integer $j\ge1$ supplied in unary, outputs a finite simple undirected $d$-regular graph $G_j$ within $K(j+1)^a$ bit operations, with strictly increasing vertex counts $n_j=|V(G_j)|$, and such that
--
--   $$
--   |\Gamma_{G_j}(S)\setminus S|\ \ge\ (d-2-\delta)|S|\qquad\text{for every }S\subseteq V(G_j)\text{ with }1\le |S|\le\eta n_j?
--   $$
--
--   A finite simple undirected graph has no loops or multiple edges. It is $d$-regular if each vertex has exactly $d$ distinct neighbors. Its labeled vertex set is $[n_j]=\{1,\ldots,n_j\}$. For $S\subseteq[n_j]$, define
--
--
--   $$
--
--   \Gamma_{G_j}(S)=\{v\in[n_j]:\ \exists u\in S,\ \{u,v\}\in E(G_j)\}.
--
--   $$
--
--
--   The left side in the target counts distinct neighbors outside $S$, not edges leaving $S$, not neighbors counted with multiplicity, and not neighbors inside $S$. The cutoff $\eta n_j$ is a real number; the condition is imposed on every integer set size satisfying the displayed inequality. Empty sets impose no requirement. The same positive $\eta$ works for the entire family at the fixed values of $\delta,d$.
--
--   The output of $A$ is $n_j$ in binary followed by an explicit list of the edges, each an unordered pair of distinct binary vertex labels, with delimiters. Isolated vertices would still be specified by $n_j$, although none occur for $d\ge3$. Reading the unary index, all computation and every output bit count in the bound. The machine has a finite program, no random bits, advice, oracle or uncharged preprocessing. It must work on every $1^j$, not merely on infinitely many selected indices. The integers $n_j$ must increase strictly, so the construction gives arbitrarily large graphs; an allowed family need not contain every admissible vertex count.
--
--   The degree threshold $d_0$ may depend on $\delta$. After $d$ is fixed, the machine $A$ and constants $\eta,K,a$ may depend on both $\delta,d$, but not on $j$ or $S$. No algorithm uniform in $\delta,d$ is required. The construction requirement is the survey's mild explicitness convention, polynomial time in the family index, with full output charged. It does not additionally require computing one neighbor in time polynomial in $\log n_j$. Restricting positive $\delta$ and the small-set fraction to rationals loses no expansion guarantee: a smaller positive rational tolerance or fraction can be chosen when needed.
--
--   Give a complete mathematically correct Lean proof of the entire proposition, including the explicit algorithm families, their cost bounds and the expansion inequality for all indicated sets, or a complete Lean proof of its negation. Random existence alone is insufficient. A construction with a relative loss tending to zero as degree grows does not meet this additive-loss target without a proof of the displayed bound with the stated quantifier order. A result for one degree or a one-sided bipartite expansion promise does not by itself establish the proposition.
-- source:
--   TCS-6879, Explicit near-optimal vertex expanders, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6879. Shlomo Hoory; Nathan Linial; Avi Wigderson Expander Graphs and Their Applications, Author-hosted survey draft: Definition 2.3, printed pages 19–20, mild versus very explicit; Section 4.6, external-neighborhood parameter and Theorem 4.16; Open Problem 10.8, printed page 87 https://www.math.ias.edu/~avi/BOOKS/expanderbookr1.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Derandomization.lean (Atlas500.GroupC.TCS6879).

import Definitions.hex_36.hex_f5.Def_TCS500_C_Circuits

theorem TCS500.Atlas.TCS6879 :
    Atlas500.GroupC.TCS6879 := by sorry

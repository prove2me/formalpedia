-- Prove2me | Theorems.hex_82.hex_53.Thm_TCS500_Atlas_TCS6506
-- name    : TCS500.Atlas.TCS6506
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:49:45.676646+00:00
-- url     : https://prove2.me/theorems/8253f2ce-4a14-5d24-9933-4f2dee851b8a
-- title:
--   Logarithmic-round deterministic maximal independent set (TCS-6506)
-- statement:
--   Do there exist one uniform deterministic LOCAL algorithm $A$ and an absolute constant $C>0$ such that on every finite nonempty simple undirected graph with $n$ vertices, and every valid identifier assignment and port numbering, all vertices output the membership bits of a maximal independent set within
--
--
--   $$
--   C\log_2(n+2)
--   $$
--
--
--   synchronous communication rounds? Vertices may know $n$ and the maximum degree. No random bits are available, and the constant is independent of graph degree.
--
--   The network is the input graph $G=(V,E)$, which can be disconnected and can have isolated vertices. Its maximum degree $\Delta$ may be any integer from zero to $n-1$. A set $I\subseteq V$ is independent if no edge has both endpoints in $I$. It is maximal if every vertex outside $I$ has a neighbor in $I$. This is inclusion maximality, not maximum cardinality. Each vertex outputs exactly one bit indicating its own membership, and the joint labeling must satisfy both conditions on every instance.
--
--   Identifiers are arbitrary pairwise distinct integers from $\{1,\ldots,n^2\}$. At a vertex of degree $d$, its incident edges receive distinct local ports $1,\ldots,d$; port numbers at the two endpoints need not agree. Initially a vertex knows its own identifier, its degree and ports, the identifiers of its neighbors, the exact $n$ and the exact $\Delta$. Supplying neighbor identifiers initially saves at most the one round required to exchange them.
--
--   In each LOCAL round every vertex may perform an arbitrary finite deterministic local computation and send a separate finite binary message to each neighbor. The message lengths and local working memory are unrestricted. Messages arrive before the next round. Communication is possible only along graph edges; there is no centralized graph preprocessing, shared memory, nonuniform advice or external oracle. Every local computation terminates. All vertices execute one finite program independent of the graph size, with the listed information as input.
--
--   A halted vertex has fixed its output and may subsequently send dummy messages. The round count is elapsed synchronous time until all vertices have output, not the sum of their work or a count of active rounds. The displayed bound includes all graphs, identifiers, ports and degrees simultaneously. The use of $\log_2(n+2)$ handles the one-vertex case; after changing the constant it is equivalent to an eventual $O(\log n)$ guarantee on $n\ge2$.
--
--   For a correct algorithm $A$, let $T_A(n)$ be the largest elapsed round count on the allowed instances of exactly $n$ vertices. The question is $\exists A\,\exists C>0\,\forall n\ge1:T_A(n)\le C\log_2(n+2)$. Its negation must exclude every correct uniform deterministic program, not merely algorithms using a particular decomposition or rounding method.
--
--   Give a complete mathematically correct Lean-checked construction and analysis of a correct uniform deterministic algorithm with the displayed bound, or a proof of the full negation. A polylogarithmic bound with exponent greater than one, a randomized algorithm, a degree-dependent constant, or a result restricted to a special graph family is insufficient.
-- source:
--   TCS-6506, Logarithmic-round deterministic maximal independent set, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6506. Mohsen Ghaffari and Christoph Grunau Near-Optimal Deterministic Network Decomposition and Ruling Set, and Improved MIS, FOCS 2024; Section 1.4 and Theorem 1.3 https://arxiv.org/abs/2410.19516. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Network.lean (AtlasA.TCS6506).

import Definitions.hex_2f.hex_55.Def_TCS500_A_Network

theorem TCS500.Atlas.TCS6506 :
    AtlasA.TCS6506 := by sorry

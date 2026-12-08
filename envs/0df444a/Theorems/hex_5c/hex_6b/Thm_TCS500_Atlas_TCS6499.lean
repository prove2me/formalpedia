-- Prove2me | Theorems.hex_5c.hex_6b.Thm_TCS500_Atlas_TCS6499
-- name    : TCS500.Atlas.TCS6499
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:49:46.744436+00:00
-- url     : https://prove2.me/theorems/5c6b547e-7777-5e3f-a3e4-94a279e66c52
-- title:
--   Sublogarithmic distributed MIS (TCS-6499)
-- statement:
--   Does there exist one uniform classical randomized LOCAL algorithm $A$, taking a positive integer confidence parameter $h$, such that for every fixed $h\ge1$, on every $n$-vertex simple undirected graph with $n\ge2$, its vertex outputs form a maximal independent set with probability at least $1-n^{-h}$, and its worst-case elapsed round count $T_A(n,h)$ satisfies
--
--
--   $$
--
--   \lim_{n\to\infty}\frac{T_A(n,h)}{\log_2 n}=0?
--
--   $$
--
--
--   The guarantee ranges over all degrees, all valid distinct identifier assignments and all port numberings. Local computation, storage and message lengths are unrestricted; vertices have private random bits and may know $n$ and the maximum degree.
--
--   The network is the input finite simple undirected graph $G=(V,E)$; disconnected graphs and isolated vertices are included. Vertex $v$ eventually outputs a bit $b_v$. Set $I=\{v:b_v=1\}$. Independence requires that no edge have both endpoints in $I$, and maximality requires that every vertex outside $I$ have a neighbor in $I$. Maximal does not mean maximum cardinality. For the one-vertex graph the algorithm must output its vertex, without an asymptotic restriction beyond finite time.
--
--   Vertices have pairwise distinct identifiers in $\{1,\ldots,n^2\}$. Each vertex initially knows its own identifier, its degree, the identifiers of its neighbors, the exact $n$, the exact maximum degree $\Delta$, and $h$. An arbitrary port numbering bijectively labels each vertex's incident edges by the integers from one to its degree. The two endpoints need not give an edge the same port number. Knowing neighbors initially instead of after an identifier-exchange round changes the count by at most one round and does not change the little-o target.
--
--   The LOCAL model runs in synchronous rounds. Each vertex can send a different finite binary message of arbitrary length along each incident edge, with messages delivered before the next round. There are no other channels, graph preprocessing, advice strings or shared random tape. Each vertex runs the same finite program with its own sequence of independent fair random bits. Local storage and intermediate computation are unbounded but must be finite and terminate on every random tape between rounds. The program is uniform over $n,\Delta,h$ and vertex identifiers. After a vertex emits its output it may send fixed dummy messages until all vertices have finished.
--
--   For fixed $n,h$, $T_A(n,h)$ is the supremum of the number of elapsed rounds until all outputs are available, over every graph with exactly $n$ vertices, identifiers, ports and random tapes. This supremum must be finite. The displayed success probability concerns the entire output labeling simultaneously on each particular input, not each vertex separately. The time guarantee holds even on tapes on which the output is wrong.
--
--   The limit means that for every $\varepsilon>0$ and every fixed integer $h\ge1$, some $n_0$ has $T_A(n,h)\le\varepsilon\log_2n$ for every $n\ge n_0$. The threshold may depend on $h,\varepsilon$ and the program, but not on the graph, degrees or identifiers. Positive integer confidence parameters suffice for every requested real constant failure exponent. No common bound uniform in unbounded $h$ is required. This explicit confidence-input convention realizes the saved high-probability requirement.
--
--   A bound on awake rounds, expected rounds, node-average rounds, or graphs avoiding short cycles is not the all-input worst-case elapsed-round bound in the question.
--
--   Give a complete mathematically correct Lean-checked proof of existence of such a uniform algorithm, including maximality, joint success probability and the little-o limit for every fixed confidence parameter; or prove the negation of this existential statement in the specified model. A lower bound for a restricted algorithmic technique, a sublogarithmic bound only for some graph classes, or a merely expected-time bound does not settle the target.
-- source:
--   TCS-6499, Sublogarithmic distributed MIS, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6499. Seri Khoury and Aaron Schild Breaking Barriers for Distributed MIS by Faster Degree Reduction, Introduction, Open Question 1 and Theorem 1 https://arxiv.org/abs/2505.15652. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Network.lean (AtlasA.TCS6499).

import Definitions.hex_2f.hex_55.Def_TCS500_A_Network

theorem TCS500.Atlas.TCS6499 :
    AtlasA.TCS6499 := by sorry

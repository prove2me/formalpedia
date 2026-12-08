-- Prove2me | Theorems.hex_54.hex_9e.Thm_TCS500_Atlas_TCS6628
-- name    : TCS500.Atlas.TCS6628
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:28.0145+00:00
-- url     : https://prove2.me/theorems/549e4e25-9ca9-5673-9ab3-c0ec0a6b48f0
-- title:
--   FPRAS for counting perfect matchings (TCS-6628)
-- statement:
--   Does there exist one uniform probabilistic algorithm $A$ and integers $C,k\ge1$ such that, for every finite undirected simple graph $G$ and every rational $\varepsilon\in(0,1)$, $A(G,\varepsilon)$ halts on every random tape within
--
--
--   $$
--   C\bigl(N+\lceil1/\varepsilon\rceil+1\bigr)^{k}
--   $$
--
--
--   Turing-machine steps and outputs a nonnegative rational $\widehat Z$ satisfying
--
--
--   $$
--   \Pr\bigl[(1-\varepsilon)Z(G)\le\widehat Z\le(1+\varepsilon)Z(G)\bigr]\ge\frac34?
--   $$
--
--
--   Here $Z(G)$ is the number of perfect matchings, $N$ is the complete input bit length defined below, and, whenever $Z(G)=0$, every run must output zero. This is the existence question for a fully polynomial randomized approximation scheme on general unweighted graphs.
--
--   For every integer $n\ge0$, a graph has labeled vertex set $[n]=\{0,\ldots,n-1\}$ and an arbitrary subset of the unordered pairs of distinct vertices as its edges. It has no loops, parallel edges or weights. A matching is a subset of edges with pairwise disjoint endpoints; it is perfect when every vertex is incident to exactly one of its edges. Each such edge set is counted once, regardless of order or orientation. Thus $Z(G)\in\mathbb N$, an odd-order graph has count zero, and the empty graph has count one, from its empty matching. The domain includes disconnected graphs, isolated vertices, odd cycles and arbitrarily large degrees, with no bipartiteness, density, planarity, expansion, or existence promise.
--
--   Use the following explicit finite encoding. The graph is encoded by $1^{n}0$ followed by one adjacency bit for each pair $0\le i<j<n$, in lexicographic order. This includes the full vertex set even when there are no edges and is polynomially equivalent to an explicit vertex-and-edge list. Write $\varepsilon=r/s$ in lowest terms with integers $0<r<s$. Let $b(t)$ be the ordinary binary expansion of a nonnegative integer, with $b(0)=0$, and let $E(t)=1^{|b(t)|}0b(t)$. Append $E(r)E(s)$ to the graph encoding. The total length is $N$; the numerical value of $1/\varepsilon$, not just the length of its encoding, may enter the time bound. The output has the form $E(u)E(v)$ with integers $u\ge0,v\ge1$, meaning $\widehat Z=u/v$; reduction to lowest terms is not required.
--
--   An algorithm is one finite multitape probabilistic Turing-machine program with a read-only input tape, finitely many work tapes over fixed finite alphabets, and an output tape. Each ordinary transition and each newly requested independent fair bit costs one step. Its probability space is the infinite product of fair bits, and the clock bound must hold on every tape for every valid input. Reading, arithmetic, storage operations and writing the whole rational output are all charged. There is no advice, oracle, nonuniform dependence on the graph or accuracy, or unit-cost operation on unbounded integers. No guarantee is needed on malformed inputs. The same $A,C,k$ must work for all graphs and all valid accuracies; success is per input and is not an average over a graph distribution.
--
--   The estimate has relative multiplicative error. In particular, an additive error guarantee on the raw count or on its logarithm is a different condition. Requiring deterministic zero output when no perfect matching exists is a harmless normalization of the usual FPRAS question because perfect-matching existence on general graphs is deterministically decidable in polynomial time. The probability $3/4$ is fixed, and no random output is required to be an actual matching. This card asks whether the approximation algorithm exists; it does not ask for the numerical value of a fixed graph’s count at the catalogue’s default absolute tolerance.
--
--   Give a complete, mathematically correct proof checked in Lean of the proposition above or its logical negation. A positive answer must specify a finite uniform algorithm and constants $C,k$, and prove its every-random-tape clock, output encoding, exact zero behavior and per-input relative-error probability for every graph and rational accuracy. A negative answer must rule out every such algorithm and every such polynomial bound; it need not consist of a single finite counterexample graph. Failure or slow mixing of a particular algorithm family does not prove that negation. A conditional impossibility theorem is only a conditional result unless its hypothesis is also proved. Exact exponential-time counting, constant-factor approximation without arbitrary requested accuracy, algorithms only for bipartite or dense graphs, and approximation of the total number of all matchings do not meet the target.
-- source:
--   TCS-6628, FPRAS for counting perfect matchings, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6628. Mark Jerrum; Alistair Sinclair Approximating the Permanent, SIAM Journal on Computing 18(6):1149–1178, DOI 10.1137/0218077; §4 Corollaries 4.4–4.5, PDF p. 18: weighted theorem uses unary edge weights, unweighted all-matchings corollary is unrestricted https://webspace.maths.qmul.ac.uk/m.jerrum/papers/SIAMperm.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Algorithms.lean (Atlas500.GroupC.TCS6628).

import Definitions.hex_30.hex_ef.Def_TCS500_C_Machines

theorem TCS500.Atlas.TCS6628 :
    Atlas500.GroupC.TCS6628 := by sorry

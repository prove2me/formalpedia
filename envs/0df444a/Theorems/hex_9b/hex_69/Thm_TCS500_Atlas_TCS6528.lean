-- Prove2me | Theorems.hex_9b.hex_69.Thm_TCS500_Atlas_TCS6528
-- name    : TCS500.Atlas.TCS6528
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:52:06.603934+00:00
-- url     : https://prove2.me/theorems/9b69d284-1ada-5d87-b8da-13b1e316ca88
-- title:
--   Unknot recognition in polynomial time (TCS-6528)
-- statement:
--   Do there exist a deterministic Turing machine $M$, a real constant $C>0$, and an integer $k\ge1$ such that, for every valid explicit knot-diagram encoding $D$ of bit length $N$, the machine halts within $C(N+1)^k$ steps and outputs
--
--
--   $$
--
--   M(D)=1
--   \quad\Longleftrightarrow\quad
--   \text{the knot represented by }D\text{ is ambient isotopic to the unknot}?
--
--   $$
--
--
--   It must output zero for every nontrivial knot. The same machine and constants must work for all diagrams, without auxiliary certificates or advice.
--
--   The $3$-sphere is $S^3=\{x\in\mathbb R^4:\sum_{i=1}^4x_i^2=1\}$, equivalently the one-point compactification of $\mathbb R^3$. A tame knot is an embedded circle in $S^3$ that can be carried by an ambient isotopy to a finite polygonal embedded circle in $\mathbb R^3$. Wild embeddings are excluded.
--
--   An ambient isotopy is a continuous map $H:S^3\times[0,1]\to S^3$ such that each $H_t=H(\,\cdot\,,t)$ is a homeomorphism and $H_0$ is the identity. Two knots have the same type if some such $H_1$ takes one onto the other. The unknot is the type of a round planar circle. Knots are not given an orientation.
--
--   A knot diagram is a plane drawing of one immersed circle with finitely many transverse double crossings and a choice of overpassing strand at every crossing. The drawing determines a tame knot by separating the two strands locally in the third coordinate. Its input representation is combinatorial, so real coordinates are unnecessary.
--
--   For a diagram with $n\ge1$ crossings, encode a connected graph with $n$ vertices and four half-edges at each vertex. A half-edge is one end of an edge; an explicitly listed pairing of the $4n$ half-edges forms the edges. Loops and parallel edges are allowed. At every vertex list the four incident half-edges in cyclic order, and mark which of the two opposite pairs is overpassing. The other pair is underpassing. Also designate one face as the outer face.
--
--   The cyclic orders must define a cellular embedding in the sphere: replace each vertex by an oriented disc, join paired half-edges by bands respecting the orders, and cap each resulting boundary circle by a disc. The resulting surface must be a sphere. Equivalently for this connected rotation system, its face cycles must give Euler characteristic $n-2n+f=2$, where $f$ is their count. The outer face gives a plane drawing.
--
--   Following edges and continuing through the opposite half-edge at each crossing must trace a single unoriented closed component. Thus the representation describes a knot, not a multi-component link. A separate fixed code represents the crossing-free circle. All indices, pairings, cyclic lists and crossing bits are written explicitly in binary with fixed delimiters. They can be checked combinatorially in polynomial time; malformed encodings may be rejected.
--
--   The parameter $N$ is the length of the supplied finite encoding. A standard indexing uses $O(n\log(n+1))$ bits, with the crossing-free code handled separately. It is neither the smallest possible crossing number of the knot nor the length of a compressed program describing a larger diagram.
--
--   The algorithm is a single finite deterministic Turing-machine program with finitely many tapes. A step reads and writes a bounded number of tape symbols; arbitrary-length integer operations are not unit-cost operations. It receives no spanning disc, invariant, simplification sequence, random bits, oracle or length-dependent advice. The required output is one bit, not an isotopy or diagram simplification.
--
--   Provide a complete mathematically correct proof checked in Lean of the displayed proposition or its logical negation. A positive proof must establish the algorithm’s correct answer on every valid diagram and one polynomial worst-case bit-time bound. A negative proof must exclude every deterministic polynomial-time recognizer in this input model, rather than only a selected algorithm or simplification rule. Short certificates, polynomial-length move sequences and successful finite experiments do not by themselves prove deterministic polynomial running time. The existence statement is binary and has no numerical approximation tolerance.
-- source:
--   TCS-6528, Unknot recognition in polynomial time, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6528. Joel Hass; Jeffrey C. Lagarias; Nicholas Pippenger The Computational Complexity of Knot and Link Problems, FOCS 1997 precursor; arXiv 3 July 1998; Journal of the ACM 46(2), 185–211, 1999; NP certificate and deterministic complexity https://arxiv.org/abs/math/9807016. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/KnotDiagrams.lean (Atlas500.B.KnotDiagrams.unknotInP).

import Definitions.hex_85.hex_75.Def_TCS500_B_OracleGeometry

theorem TCS500.Atlas.TCS6528 :
    Atlas500.B.KnotDiagrams.unknotInP := by sorry

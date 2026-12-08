-- Prove2me | Theorems.hex_a6.hex_33.Thm_TCS500_Atlas_TCS7222
-- name    : TCS500.Atlas.TCS7222
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:49:55.153415+00:00
-- url     : https://prove2.me/theorems/a633c1a9-7fd0-5734-b657-e85eedf36611
-- title:
--   Graph isomorphism in polynomial time (TCS-7222)
-- statement:
--   Does there exist a uniform deterministic Turing machine M and fixed positive integers C,k such that on every binary input x, M halts within $C(|x|+1)^k$ transitions and accepts exactly when x encodes two isomorphic finite simple undirected graphs? Equivalently, is the language $\mathrm{GI}$ defined below in deterministic polynomial time?
--
--   For $n\ge 0$, write $[n]=\{1,\ldots,n\}$, with $[0]$ empty. A finite simple undirected graph G on $[n]$ has an adjacency matrix $A_G\in\{0,1\}^{n\times n}$ that is symmetric with zero diagonal. Its vertices are labeled; its edges are unordered pairs of distinct vertices. Encode a pair G,H by $1^n0$, followed by the full row-major matrix of G, followed by $1^m0$ and the full row-major matrix of H. The total binary length is $N=n^2+m^2+n+m+2$. Extra trailing bits, missing entries, or nonsymmetric or nonzero-diagonal matrices make an encoding malformed. Graphs G,H are isomorphic, written $G\cong H$, if there is a bijection $\pi:[n]\to[m]$ such that $A_G(i,j)=A_H(\pi(i),\pi(j))$ for every $i,j\in[n]$. If $n\ne m$, no such bijection exists; the two empty graphs are isomorphic. All valid graph pairs are in the domain, without degree, connectivity, automorphism, sparsity or random-input promises. Computation receives the entire binary string, rather than an oracle or succinctly generated adjacency matrix. The computation model is one uniform classical multitape Turing machine with a finite program, finite tape alphabets, a read-only input tape and initially blank work tapes. In one transition each tape head moves at most one cell. Time counts all transitions, including input access and internal computation. Polynomial time means a bound $C(N+1)^k$ for fixed positive integers C,k, independent of the input and of the graph sizes. There is no advice, prover, witness supplied with the input, graph-isomorphism oracle or uncounted preprocessing. The machine is deterministic and must always answer correctly. The language $\mathrm{GI}$ contains exactly the valid encodings with $G\cong H$; malformed encodings are rejected. Use the shared definition of [P](https://vaclavrozhon.github.io/atlas/definitions.html#p-np). Ordinary vertex-permutation isomorphism is the equivalence relation in the target.
--
--   Give a complete Lean-checked proof that the specified language $\mathrm{GI}$ belongs to P, or that $\mathrm{GI}\notin\mathrm{P}$. A positive answer must establish one deterministic machine, fixed polynomial bounds and correctness on every input, including rejection of malformed strings. A negative answer must exclude every such polynomial-time machine; a lower bound for only one algorithm, invariant or representation does not suffice. No isomorphism witness or canonical representative must be output: the target is decision.
-- source:
--   TCS-7222, Graph isomorphism in polynomial time, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7222. László Babai Graph Isomorphism in Quasipolynomial Time, STOC 2016, pp. 684–697; arXiv v1 December 2015, v2 January 2016. Main theorem must be read with the January 2017 author correction. https://arxiv.org/abs/1512.03547. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Machines.lean (Atlas500.GroupC.TCS7222).

import Definitions.hex_30.hex_ef.Def_TCS500_C_Machines

theorem TCS500.Atlas.TCS7222 :
    Atlas500.GroupC.TCS7222 := by sorry

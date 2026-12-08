-- Prove2me | Theorems.hex_cc.hex_6d.Thm_TCS500_Atlas_TCS7112
-- name    : TCS500.Atlas.TCS7112
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:38.411586+00:00
-- url     : https://prove2.me/theorems/cc6ddbe9-4d3e-5fbb-9fb1-220156d45598
-- title:
--   Output-polynomial hypergraph transversal enumeration (TCS-7112)
-- statement:
--   Do a deterministic Turing algorithm $A$ and constants $C,c>0$ exist such that, for every explicitly given finite hypergraph $H$, $A$ outputs every inclusion-minimal transversal exactly once and terminates within $C(N(H)+N_{\mathrm{out}}(H)+1)^c$ bit steps? Here $N(H)$ and $N_{\mathrm{out}}(H)$ are the encoded input and total output lengths.
--
--   $H=([n],E), n\ge 0$, is supplied as the explicit vertex list and a finite list of edges $e\subseteq [n]$, each edge an increasing list of binary vertex identifiers. Repeated edges have no effect. $N(H)$ is the bit length of this input including delimiters. A transversal is a set $T\subseteq [n]$ intersecting every $e\in E$; it is inclusion-minimal when no proper subset has this property. Output each such T as an increasing list of its binary vertex identifiers with a delimiter, in arbitrary order; no duplicate, nonminimal or incomplete output is allowed. $N_{\mathrm{out}}(H)$ is the sum of the bit lengths of these records, counting one delimiter even for $T=\varnothing$. If E is empty, the unique minimal transversal is $\varnothing$. If E contains $\varnothing$, there is no transversal and $N_{\mathrm{out}}=0$. Time includes all computation, output and termination detection. The polynomial and algorithm are independent of n, E, edge size and output size; there is no separate delay or workspace bound, advice, oracle or randomization. Use the [explicit encoding convention](https://vaclavrozhon.github.io/atlas/definitions.html#encoding).
--
--   Provide a Lean proof of a single algorithm meeting the total output-polynomial bound, including completeness, uniqueness and termination on every finite hypergraph, or a Lean proof that none exists. The target imposes no polynomial-delay or polynomial-space bound. A lower bound for one enumeration algorithm does not establish nonexistence of all algorithms.
-- source:
--   TCS-7112, Output-polynomial hypergraph transversal enumeration, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7112. Yann Strozecki Enumeration Complexity: Incremental Time, Delay and Space, Habilitation defended 23 November 2021, deposited on arXiv 29 September 2023. Section 7.1, printed p. 48 / PDF p. 54, unnumbered minimal-transversal discussion; Chapter 2 defines the enumeration problem. https://arxiv.org/abs/2309.17042. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Algorithms.lean (Atlas500.GroupC.TCS7112).

import Definitions.hex_30.hex_ef.Def_TCS500_C_Machines

theorem TCS500.Atlas.TCS7112 :
    Atlas500.GroupC.TCS7112 := by sorry

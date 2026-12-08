-- Prove2me | Theorems.hex_c1.hex_fa.Thm_TCS500_Atlas_TCS7113
-- name    : TCS500.Atlas.TCS7113
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:44:38.575572+00:00
-- url     : https://prove2.me/theorems/c1fa40fe-a958-5ad4-84d0-cd062b654ee9
-- title:
--   Derandomizing polynomial identity testing (TCS-7113)
-- statement:
--   Is polynomial identity testing for explicitly represented arithmetic circuits over the integers in deterministic polynomial time? More precisely, do a deterministic multitape Turing machine $A$, a real constant $C>0$ and an integer $k\ge1$ exist such that, on every valid circuit encoding of bit length $N$, $A$ decides whether the output is the zero formal polynomial and halts within $C(N+2)^k$ steps?
--
--   An arithmetic circuit is a finite directed acyclic graph with a designated output. Each input node is either one of the explicitly listed variables $x_1,\ldots,x_n$ or a signed integer constant given in binary. Each internal gate has two ordered predecessors and computes addition, subtraction or multiplication over $\mathbb Z$. Intermediate results may be used by several later gates; the graph need not be a formula. A topological list of all nodes, their labels, predecessor indices and the output index is supplied, with the full variable list and all bits of every constant included in the input length $N$. Repeated use of a variable or predecessor is allowed. Gates compute in the commutative polynomial ring $\mathbb Z[x_1,\ldots,x_n]$, and the zero polynomial means that every coefficient is exactly zero. No division, exponentiation, comparison, oracle or approximate-arithmetic gate is present. There is no depth restriction, multilinearity promise or bound on the number of nonzero monomials. No separate polynomial bound on total degree is promised: repeated multiplication can give a degree exponential in the circuit description length. The algorithm has access to the complete graph and labels, not only an oracle for evaluations. Its running time counts bit-level Turing-machine operations, including all work on constants and any integers it computes; unbounded-size integer operations are not free. Correctness is exact on every valid encoding, with no randomness or advice. Malformed encodings are rejected within the same polynomial bound. One fixed machine and one fixed polynomial bound must work for all numbers of variables, circuits, degrees and integer constants.
--
--   Give a complete mathematically correct proof checked in Lean that such a deterministic polynomial-time algorithm exists, or prove that no such algorithm exists in the stated bit model. A positive answer requires a uniform algorithm correct for every allowed circuit, including those of exponential degree. A negative answer must exclude every deterministic machine with any fixed polynomial time bound; a lower bound for one procedure does not suffice. Results only for formulas, restricted depth, bounded-read circuits, sparse polynomials or a restricted degree regime do not resolve the full target. An evaluation-only lower bound without the explicit circuit-description promise also does not refute it. Numerical agreement at sampled inputs does not establish a formal identity.
-- source:
--   TCS-7113, Derandomizing polynomial identity testing, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7113. Yann Strozecki Enumeration Complexity: Incremental Time, Delay and Space, Habilitation defended 23 November 2021; arXiv deposited 29 September 2023. Section 7.3.3, Lower bounds, printed page 61 (PDF page 67), explicitly discusses arithmetic-circuit PIT in P; preceding pages describe the evaluation-only setting. https://arxiv.org/abs/2309.17042. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Circuits.lean (TCS500.Full.D.pit).

import Definitions.hex_72.hex_be.Def_TCS500_D_Foundations

theorem TCS500.Atlas.TCS7113 :
    TCS500.Full.D.pit := by sorry

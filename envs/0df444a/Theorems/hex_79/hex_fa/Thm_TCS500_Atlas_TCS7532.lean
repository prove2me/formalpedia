-- Prove2me | Theorems.hex_79.hex_fa.Thm_TCS500_Atlas_TCS7532
-- name    : TCS500.Atlas.TCS7532
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:56:22.611562+00:00
-- url     : https://prove2.me/theorems/79fa66d6-5c04-5af0-b430-db12e88b5a98
-- title:
--   Containment of PPAD in PLS (TCS-7532)
-- statement:
--   Is $\mathrm{PPAD}\subseteq\mathrm{PLS}$ under uniform deterministic polynomial-time many-one search reductions? Here PPAD represents directed endpoint search and PLS represents potential-based local search, with precise definitions below. Equivalently, do there exist uniform deterministic polynomial-time computable maps $F,G$ that transform every End-of-Line input $I$ into a Localopt instance $F(I)$, and transform every accepted Localopt answer $w$ for that instance into an accepted End-of-Line answer $G(I,w)$? This asks only the displayed direction of containment.
--
--   A Boolean circuit is given by an explicit topologically ordered list of gates over fan-in-two AND and OR, unary NOT, and constants 0 and 1, with listed input nodes and ordered output nodes. Counts, gate types, wire indices and delimiters use an unambiguous binary encoding. All lists are part of the input, rather than a program generating them; the numbers of input and output bits therefore contribute to the encoding length. The notation $\{0,1\}^n$ denotes length-$n$ bit strings, and $0^n$ is the all-zero string.
--
--   Polynomial time means one uniform deterministic multitape Turing machine with a bound $a(N+1)^d$, for fixed integers $a,d\ge1$, on inputs of complete bit length $N$. All bit operations and output bits count. Machines receive and may inspect full circuit gate lists; they have no advice, oracle or randomness unless randomness is explicitly allowed below. A malformed circuit encoding is efficiently recognizable. For a search task with such an input, INVALID is its only accepted answer, and INVALID is forbidden on valid inputs. Tags and bit strings in all answers have a fixed unambiguous binary encoding.
--
--   A total NP search problem is a relation $R(x,y)$ on bit strings with a valid answer on every input $x$, a fixed polynomial bound on the length of every accepted answer $y$, and a deterministic polynomial-time test of $R(x,y)$. TFNP denotes the class of these relations. A deterministic polynomial-time many-one search reduction from $R$ to $Q$ consists of maps $F,G$ such that, for every $x$ and every valid $Q$-answer $z$ on $F(x)$, the output $G(x,z)$ is a valid $R$-answer on $x$. Both maps are uniform deterministic polynomial-time algorithms, with time measured in their full input bit lengths. Here FP means total search relations admitting a uniform deterministic polynomial-time algorithm that selects a valid answer, without requiring a unique answer.
--
--   An End-of-Line input consists of circuits $S,P:\{0,1\}^n\to\{0,1\}^n$, for $n\ge1$. The input is valid when $P(0^n)=0^n$ and $S(0^n)\ne0^n$, conditions checked by circuit evaluation. An answer is any $v\in\{0,1\}^n$ with
--
--
--   $$
--   P(S(v))\ne v\quad\text{or}\quad\bigl(v\ne0^n\ \text{and}\ S(P(v))\ne v\bigr).
--   $$
--
--
--   Thus zero is accepted only for the first condition, not merely for being the designated start. Failed input conditions, like malformed encodings, have only the answer INVALID. No global inverse promise is imposed. The graph intuition uses an edge $u\to v$ when $u\ne v$, $S(u)=v$ and $P(v)=u$; the displayed answer relation is authoritative. Answers need not lie in the component of zero. The directed endpoint principle guarantees an answer. PPAD, short for Polynomial Parity Argument, Directed, is the subclass of TFNP reducible to this End-of-Line task by the many-one search reductions just defined.
--
--   A Localopt input consists of circuits $T:\{0,1\}^m\to\{0,1\}^m$ and $V:\{0,1\}^m\to\{0,1\}^r$, where $m,r\ge1$. Read the output of $V$ as an unsigned binary integer with the first output bit most significant. A valid answer is any $w\in\{0,1\}^m$ satisfying
--
--
--   $$
--   V(T(w))\ge V(w).
--   $$
--
--
--   The circuit $T$ proposes a next state and $V$ assigns its cost; a solution is a state where that proposal does not improve the cost. A global minimum of $V$ is always an accepted answer. There is no specified starting state or reachability restriction. Malformed encodings have only INVALID as an answer. Allowing distinct state and cost widths is polynomially equivalent by padding to the equal-width formulation in the cited source. PLS, short for Polynomial Local Search, is the subclass of TFNP reducible to Localopt by the specified many-one search reductions.
--
--   The required maps $F,G$ are fixed for all circuit sizes. The output of $F$ must be a well-formed Localopt instance even on a malformed End-of-Line encoding; such inputs can be sent to a fixed trivial instance, and $G$ must then return INVALID. For every other input, correctness must hold for every accepted Localopt witness, not only for one chosen minimum or one reachable state. The time and output length of $F$ are polynomial in $|I|$; the time and output length of $G$ are polynomial in $|I|+|w|$. Consequently all output circuit sizes and the parameters $m,r$ are polynomially bounded by $|I|$. Neither map uses an oracle for solving either search task. This is one many-one reduction, not an adaptive sequence of calls. Since End-of-Line and Localopt are the defining complete tasks, existence of these maps is equivalent to the stated class containment.
--
--   Give a complete mathematically correct proof checked in Lean that the specified maps F and G exist, including their polynomial bounds and correctness for every target answer, or prove that no such pair exists in the ordinary uniform model. A single hard-looking example, an oracle separation, a query lower bound or a conditional cryptographic claim is insufficient. A positive proof need not provide an efficient algorithm for solving Localopt. Establishing only the reverse containment does not answer this card.
-- source:
--   TCS-7532, Containment of PPAD in PLS, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7532. Christos H. Papadimitriou On the Complexity of the Parity Argument and Other Inefficient Proofs of Existence, JCSS 48(3), pp. 498–532; Section 3 introduces parity search classes; Section 5, p. 530, open question (2) asks about PPA and PPAD versus FP, and question (6) asks whether PPAD is contained in PLS. Read in the University of Liverpool-hosted scan of the paper. https://doi.org/10.1016/S0022-0000(05)80063-7. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Uniform.lean (AtlasA.TCS7532).

import Definitions.hex_ec.hex_7f.Def_TCS500_A_Automata

theorem TCS500.Atlas.TCS7532 :
    AtlasA.TCS7532 := by sorry

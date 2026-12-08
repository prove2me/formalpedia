-- Prove2me | Theorems.hex_a8.hex_72.Thm_TCS500_Atlas_TCS7523
-- name    : TCS500.Atlas.TCS7523
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:56:24.699377+00:00
-- url     : https://prove2.me/theorems/a872094c-0bf5-549a-9f04-9f4ccb96cdc6
-- title:
--   Subexponential-time Circuit-SAT (TCS-7523)
-- statement:
--   Does there exist one uniform deterministic algorithm $A$, an integer $d\ge1$, a constant $K\ge1$, and a function $g:\mathbb N_{\ge1}\to\mathbb R_{\ge0}$ with $\lim_{n\to\infty}g(n)/n=0$, such that $A$ decides satisfiability of every explicitly given Boolean circuit with $n\ge1$ input variables and $s\ge0$ gates in at most
--
--
--   $$
--
--   K\,2^{g(n)}(N+1)^d
--
--   $$
--
--
--   Turing-machine bit steps? Here $N$ is the full binary encoding length, gates are binary AND and OR and unary NOT, and depth and fan-out are unrestricted. The output must be correct on every circuit. The requested bound is abbreviated $2^{o(n)}\operatorname{poly}(N)$; its exponential parameter is the number of input variables, not the number of gates or encoding bits.
--
--   Use the [De Morgan circuit basis](https://vaclavrozhon.github.io/atlas/definitions.html#boolean-circuits) with $n$ input variables, free constants 0 and 1, and one designated output. A supplied circuit has size $s$, the number of its operation gates. An input, constant or gate may serve as the output. Depth, fan-out and the growth of $s$ with $n$ are unrestricted. The polynomial overhead exponent $d$ is fixed across all these sizes.
--
--   For an assignment $a\in\{0,1\}^n$, evaluate gates in topological order using ordinary Boolean operations. Satisfiability means that at least one such assignment gives output 1. The algorithm returns exactly this yes/no answer; it need not count or enumerate satisfying assignments. All declared input nodes are explicitly listed and included in $n$, even if some are unused.
--
--   Use the [self-delimiting integer code](https://vaclavrozhon.github.io/atlas/definitions.html#sat-encoding). List the codes of $n,s$, then $n$ input-node markers, and then the $s$ gates in a topological order. Number the constants 0 and 1 first, the inputs next and the gates last. Each gate has a two-bit type tag and coded predecessor indices, all smaller than its own index. Finish with the coded output-node index, with no trailing data. Invalid encodings are outside the domain. The total length $N$ is $O((n+s)\log(n+s+2))$; the polynomial factor pays for processing the entire explicit description.
--
--   The algorithm is one classical deterministic multitape Turing machine with a finite program, no advice, no oracle and no random bits. All input processing, intermediate bit computation and output are charged. The constants, function and program are chosen before the input: the quantifier order is $\exists(A,d,K,g)\;\forall C$, subject to the displayed limit on $g$. In particular, $g$ depends only on $n$, and $d$ cannot grow with circuit size or an accuracy parameter. The limit means that for every real $\varepsilon>0$, there is an integer $N$ such that $g(n)\le\varepsilon n$ for every $n\ge N$. Thus one fixed saving $2^{(1-\delta)n}$ for a constant $0<\delta<1$ does not by itself meet this target.
--
--   Use one bit 1 for each input-node marker. The two-bit gate tags are 00 for AND, 01 for OR and 10 for NOT; 11 is unused.
--
--   Give a complete mathematically correct Lean-checked proof of the displayed proposition or its logical negation. A positive answer must supply a single deterministic algorithm, prove exact decision correctness on every encoded circuit, and prove the full charged running-time bound with fixed $d,K$ and $g(n)/n\to0$. A negative answer must unconditionally rule out every such algorithm and bound; a lower bound conditional on another conjecture establishes only that conditional statement.
--
--   An algorithm restricted to linear-size circuits, bounded depth, formulas or a fixed clause width does not establish this universal target. A running time subexponential only in $N$ or $n+s$, or a fixed positive saving in the coefficient of $n$, also does not suffice. This is a genuine existence question, not a numerical request to approximate an infimum running-time exponent.
-- source:
--   TCS-7523, Subexponential-time Circuit-SAT, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7523. Thore Husfeldt; Ramamohan Paturi; Gregory B. Sorkin; Ryan Williams Exponential Algorithms: Algorithms and Complexity Beyond Polynomial Time (Dagstuhl Seminar 13331), Summary, Background: comparison of 3-SAT, CNF-SAT and general Circuit-SAT; dated August 2013. https://www.dagstuhl.de/en/seminars/seminar-calendar/seminar-details/13331. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Derandomization.lean (Atlas500.GroupC.TCS7523).

import Definitions.hex_36.hex_f5.Def_TCS500_C_Circuits

theorem TCS500.Atlas.TCS7523 :
    Atlas500.GroupC.TCS7523 := by sorry

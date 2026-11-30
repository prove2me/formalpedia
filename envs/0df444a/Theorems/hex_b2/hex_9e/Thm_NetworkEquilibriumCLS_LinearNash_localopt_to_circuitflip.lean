-- Prove2me | Theorems.hex_b2.hex_9e.Thm_NetworkEquilibriumCLS_LinearNash_localopt_to_circuitflip
-- name    : NetworkEquilibriumCLS.LinearNash.localopt_to_circuitflip
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:11:51.788553+00:00
-- url     : https://prove2.me/theorems/b29ec2fb-39fb-4e2b-b2dc-0bc1d68d9ea6
-- title:
--   LocalOpt reduces to Circuit-Flip (JPY88, Theorem 1)
-- statement:
--   **LocalOpt reduces to Circuit-Flip** (Johnson, Papadimitriou & Yannakakis, *How easy is local search?*, JCSS 37 (1988), Theorem 1, pp.86–87: "FLIP is PLS-complete").
--
--   Let LocalOpt be the canonical PLS-complete problem: given Boolean circuits $p,g:[2^n]\to[2^n]$ (a potential and a neighbour function), find $v\in[2^n]$ with
--   $$p(g(v))\ \ge\ p(v).$$
--   Let Circuit-Flip be the problem: given a feedback-free Boolean circuit $C$ with $N$ inputs, find an input $s\in\{0,1\}^N$ whose circuit value $C(s)=\sum_j 2^j y_j(s)$ is not increased by flipping any single bit of $s$.
--
--   Then LocalOpt is polynomial-time search reducible to Circuit-Flip: there are polynomial-time maps $f$ (instances) and $h$ (answers) such that, for every valid LocalOpt instance $x=(p,g)$, $f(x)$ is a valid Circuit-Flip instance and, for **every** locally optimal input $s$ of the circuit $f(x)$, $h(x,s)$ is a LocalOpt solution of $x$.
--
--   This is the first step of the classical chain LocalOpt $\le$ Circuit-Flip $\le$ Max-Cut/Flip that shows weighted local Max-Cut to be PLS-hard. JPY88 prove it for an arbitrary PLS problem by passing to an intermediate problem with Hamming-distance-one neighbourhoods whose cost function is then computed by a circuit (proof of Theorem 1, p.87).
--
--   **Formalization Note** LocalOpt is `ConstrSOSP.LocalOpt` (arXiv:2604.02285, Definition 4.1) and Circuit-Flip is `circuitFlipSearch` (maximization form, which JPY88 note is equivalent to the minimization form, p.86). Reductions are `CardinalMatching.SearchReduces` (polynomial time on Cook's Turing machines, correctness for every answer).
-- source:
--   Johnson, Papadimitriou, Yannakakis, How easy is local search?, J. Comput. Syst. Sci. 37 (1988) 79-100, Section 3, Theorem 1, pp.86-87; LocalOpt: arXiv:2604.02285 Definition 4.1 p.17

import Mathlib
import Definitions.hex_39.hex_50.Def_NetworkEquilibriumCLS_LinearNash_CircuitFlip
import Definitions.hex_11.hex_b0.Def_ConstrSOSP_LocalOpt
import Definitions.hex_c2.hex_67.Def_CardinalMatching_SearchReduces

namespace NetworkEquilibriumCLS.LinearNash

theorem localopt_to_circuitflip :
    CardinalMatching.SearchReduces ConstrSOSP.LocalOpt circuitFlipSearch := by sorry

end NetworkEquilibriumCLS.LinearNash

-- Prove2me | Theorems.hex_61.hex_27.Thm_NetworkEquilibriumCLS_LinearNash_circuitflip_to_norflip
-- name    : NetworkEquilibriumCLS.LinearNash.circuitflip_to_norflip
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:42:44.319781+00:00
-- url     : https://prove2.me/theorems/6127e93e-cd7f-5cdf-a552-ee9a73e048b8
-- title:
--   Circuit-Flip reduces to Circuit-Flip on normal-form NOR circuits
-- statement:
--   **Circuit-Flip** (maximization, Johnson–Papadimitriou–Yannakakis; Definition 4.4.1 of the dissertation) has polynomial-time search reductions to **Circuit-Flip on normal-form NOR circuits**.
--
--   An instance of Circuit-Flip is a feedback-free Boolean circuit $C$ with AND, OR and NOT gates, $n$ inputs and $m$ outputs. An answer is an input $s\in\{0,1\}^n$ whose output value $C(s)$, read as a binary number, is at least $C(s')$ for every one-bit flip $s'$ of $s$. The target problem (`norFlipSearch`) has the same answers, but its instances are NOR circuits in the normal form assumed without loss of generality in the proof of Theorem 4.4.2 (p.98). In that form:
--
--   1. the gates are fan-in-two NOR gates in topological order;
--   2. $G_1,\dots,G_m$ output the value bits and $G_{m+1},\dots,G_{2m}$ their negations;
--   3. two disjoint gate blocks $G_{2m+1..2m+n}$ and $G_{2m+n+1..2m+2n}$ both output a strictly improving one-bit flip of the input if one exists, and the input itself otherwise;
--   4. the last $n$ gates are the input copies $G_{N-n+k}=\mathrm{NOR}(X_k,X_k)$, and no other gate reads an input.
--
--   Formally, there are polynomial-time maps $f$ (instances) and $g$ (answers) such that for every code $x$ of a feedback-free circuit $C$, $f(x)$ is the code of a well-formed normal-form NOR circuit $D$ satisfying the specification. Moreover, for every answer $t$ of $D$, $g(x,t)$ is an answer of $C$.
--
--   The normal form is obtained as in Proposition 2.4.3 of the dissertation (every circuit can be rewritten with NOR gates). It is then extended by $n$ further copies of the circuit evaluating all one-bit flips, an $m$-bit comparator, and a priority selector for the first improving flip.
-- source:
--   T. Tscheuschner, The Complexity of Local Max-Cut, PhD dissertation, University of Paderborn, 2012 (https://digital.ub.uni-paderborn.de/hsx/download/pdf/442308), Definition 4.4.1 and the five assumptions in the proof of Theorem 4.4.2, printed p.98 (PDF p.108); Proposition 2.4.3

import Definitions.hex_39.hex_50.Def_NetworkEquilibriumCLS_LinearNash_CircuitFlip
import Definitions.hex_37.hex_ee.Def_NetworkEquilibriumCLS_LinearNash_NorFlip

theorem NetworkEquilibriumCLS.LinearNash.circuitflip_to_norflip : NetworkEquilibriumCLS.LinearNash.SearchReduces NetworkEquilibriumCLS.LinearNash.circuitFlipSearch NetworkEquilibriumCLS.LinearNash.norFlipSearch := by sorry

-- Prove2me | Theorems.hex_6b.hex_55.Thm_TCS500_Atlas_TCS0020
-- name    : TCS500.Atlas.TCS0020
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:44:21.767881+00:00
-- url     : https://prove2.me/theorems/6b55a69c-0831-5b3d-bf2e-41e30736a166
-- title:
--   Polynomial-size circuits for EXP (TCS-0020)
-- statement:
--   Is $\mathrm{EXP}\not\subseteq\mathrm{P/poly}$? More explicitly, does there exist a language $L\subseteq\{0,1\}^{*}$, decidable by one deterministic exponential-time algorithm, whose circuit complexity $\operatorname{CC}_{\mathrm{DM}}(L_n)$ satisfies
--
--   $$
--   \forall C\geq1\;\forall k\in\mathbb N_{\geq1}\;\forall n_0\geq1\;\exists n\geq n_0:\quad \operatorname{CC}_{\mathrm{DM}}(L_n)>C(n+1)^{k}?
--   $$
--
--   Use the shared definitions of [EXP](https://vaclavrozhon.github.io/atlas/definitions.html#exponential-time), [P/poly](https://vaclavrozhon.github.io/atlas/definitions.html#advice) and [Boolean circuits](https://vaclavrozhon.github.io/atlas/definitions.html#boolean-circuits). Write $L_n$ for the characteristic function of $L$ on $n$-bit strings and $\operatorname{CC}_{\mathrm{DM}}(L_n)$ for its minimum exact circuit size. Binary AND/OR and unary NOT gates count; inputs, constants and wires are free. This specifies the former “noninput gates” convention: charging the two available constants would change size by at most two and leave this polynomial-size question unchanged.
--
--   The EXP algorithm is one uniform deterministic multitape Turing machine, with no promise, advice or oracle. The circuits are nonuniform; their choices at different lengths need not be computable. One language must defeat every polynomial size bound, at arbitrarily large lengths for each bound. No eventually-everywhere superpolynomial lower bound is required.
--
--   The source uses exponential-time notation in a truth-table generation discussion; this card uses the standard union defining EXP. Replacing EXP by $\mathrm E=\mathrm{DTIME}(2^{O(n)})$ gives an equivalent class-containment question by polynomial padding.
--
--   Provide a complete Lean-checked proof of $\mathrm{EXP}\not\subseteq\mathrm{P/poly}$, including an EXP language and the quantified superpolynomial lower bound, or prove its negation $\mathrm{EXP}\subseteq\mathrm{P/poly}$. Different hard languages for different fixed exponents, a lower bound for a restricted gate basis, or a consistency theorem alone do not settle the question.
-- source:
--   TCS-0020, Polynomial-size circuits for EXP, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-0020. Avi Wigderson Mathematics and Computation, Locally saved draft dated 6 August 2019, Section 8.4, Conjecture 8.6; printed p. 86. https://www.math.ias.edu/files/mathandcomp.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Circuits.lean (AtlasA.TCS0020).

import Definitions.hex_59.hex_d0.Def_TCS500_A_Foundations

theorem TCS500.Atlas.TCS0020 :
    AtlasA.TCS0020 := by sorry

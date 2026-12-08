-- Prove2me | Theorems.hex_b9.hex_40.Thm_TCS500_Atlas_TCS0055
-- name    : TCS500.Atlas.TCS0055
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:44:26.21697+00:00
-- url     : https://prove2.me/theorems/b9405292-bf30-5377-a58a-c0c4e3f37d3f
-- title:
--   Sum-of-square-roots problem (TCS-0055)
-- statement:
--   Does the sum-of-square-roots decision problem belong to deterministic polynomial time? An instance explicitly gives an integer $n\ge1$, signed integers $c_1,\ldots,c_n$, and positive integers $a_1,\ldots,a_n$, all in binary. The required answer is whether
--
--
--   $$
--
--   E(c,a)=\sum_{i=1}^{n}c_i\sqrt{a_i}\ \ge0,
--
--   $$
--
--
--   where each square root is the nonnegative real square root. There is no promise that $E\ne0$, that the radicands are distinct or square-free, or that their magnitudes are polynomial in $n$. The target is one uniform deterministic algorithm with a polynomial bound in the total input bit length. This selects the standard algorithmic question explicitly stated in the newer sources; the original TOPP entry principally asks for tight separation bounds, a related quantitative question distinguished below.
--
--   For $a>0$, $\sqrt a$ denotes the unique real $r\ge0$ with $r^2=a$. Coefficients may be positive, negative or zero, and repeated terms are permitted. The comparison is exact: when $E=0$ the answer is yes, however close a nonzero $E$ is to zero. No approximate value of $E$, promise of a numerical gap or factorization of the radicands is supplied.
--
--   Fix the following binary encoding. For an integer $r\ge0$, let $\ell$ be the bit length of $r+1$; its code is $\ell$ one-bits, one zero-bit and the $\ell$-bit binary expansion of $r+1$. A signed integer $c$ is encoded by the code of $2c$ if $c\ge0$, and of $-2c-1$ otherwise. A valid instance is the code for $n\ge1$, followed by the signed code for $c_i$ and the code for $a_i\ge1$, for each $i=1,\ldots,n$ in order, with no trailing bits. Write $L$ for the full encoded length. Define the language $Q\subseteq\{0,1\}^{*}$ to consist exactly of valid encodings for which $E(c,a)\ge0$; every malformed string is outside $Q$.
--
--   Computation uses a deterministic multitape Turing machine with finite control, one read-only input tape and a fixed finite number of initially blank work tapes. Its fixed alphabet is $\{0,1,\#,\square\}$, with $\square$ blank. Tapes have nonnegative integer cell indices, all heads start at zero, and the input tape holds the input bits followed by blanks. One transition reads all scanned symbols, updates the state, writes at most one symbol on each work tape and moves each head by at most one cell; a left move at zero stays at zero. Two halting states output zero and one. Each transition costs one, including all parsing and arithmetic work. The program and number of tapes are independent of the instance. There is no advice, randomness, oracle, exact-real register or unit-cost square-root instruction.
--
--   The statement $Q\in\mathrm{P}$ means
--
--
--   $$
--
--   \exists M\ \exists C\in\mathbb N_{\ge1}\ \exists d\in\mathbb N_{\ge0}\
--   \forall x\in\{0,1\}^{*}:
--
--   $$
--
--
--   the single machine $M$ halts within $C(|x|+1)^d$ transitions and outputs one exactly when $x\in Q$. Thus the clock holds on every binary input, and all binary magnitudes contribute to the measured length. No running-time dependence exponential in $n$, in the largest radicand or in its bit length is hidden in the polynomial constants.
--
--   An accepted answer is a complete, mathematically correct proof checked in Lean that $Q\in\mathrm{P}$, or that $Q\notin\mathrm{P}$, for the stated encoding and machine model. A positive answer must provide the one finite machine and polynomial constants and prove termination, the uniform time bound and both correctness directions on all inputs. A negative answer must show that for every such machine $M$ and every $C\ge1,d\ge0$, some binary input either is not answered within $C(|x|+1)^d$ transitions or is answered incorrectly.
--
--   A proof for equality testing alone, unary inputs, a fixed number of terms, inputs separated from zero by a promised gap, or a unit-cost real-arithmetic model does not meet the criterion. Nor does a lower bound against a particular numerical procedure prove the negative answer. This is an unconditional yes/no complexity question: a conditional separation of complexity classes or a merely conditional algorithm does not decide it.
-- source:
--   TCS-0055, Sum-of-square-roots problem, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-0055. Erik D. Demaine; Joseph S. B. Mitchell; Joseph O’Rourke, editors The Open Problems Project, Problem 33: Sum of Square Roots, Statement, Motivation, Partial and Related Results, and revision history; last listed revision 9 September 2009. The main statement asks for tight separation bounds; Motivation expressly distinguishes those bounds from polynomial-time sign computation. Accessed 16 September 2026. https://topp.openproblem.net/p33. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Arithmetic.lean (TCS500.Full.D.sqrtSum).

import Definitions.hex_72.hex_be.Def_TCS500_D_Foundations

theorem TCS500.Atlas.TCS0055 :
    TCS500.Full.D.sqrtSum := by sorry

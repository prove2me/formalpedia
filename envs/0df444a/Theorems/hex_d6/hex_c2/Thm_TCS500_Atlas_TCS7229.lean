-- Prove2me | Theorems.hex_d6.hex_c2.Thm_TCS500_Atlas_TCS7229
-- name    : TCS500.Atlas.TCS7229
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:52:36.491949+00:00
-- url     : https://prove2.me/theorems/d6c2731b-2243-59ef-881a-69d1c98b19a0
-- title:
--   Key agreement from one-way functions (TCS-7229)
-- statement:
--   Does the existence of a classical one-way function imply the existence of a classical two-party key-agreement protocol in the plain public-channel model below? The parties must output $\lambda$-bit keys with negligible disagreement, and either honest key must be computationally indistinguishable from an independent uniform key given the entire public transcript. This is the unrelativized existence implication, allowing arbitrary constructions and security proofs, including those that inspect the program implementing the one-way function.
--
--   The security parameter is an integer $\lambda\geq1$, given as the unary string $1^{\lambda}$. Every algorithm has one finite program for all parameters and is a classical Turing machine operating on bits; no nonuniform advice or oracle is available. A probabilistic polynomial-time (PPT) algorithm uses independent fair random bits and has a polynomial worst-case running-time bound on every input and every random tape. For standalone algorithms, the bound is in the total input length. Machine steps, reading and writing bits, and producing outputs all count. Each algorithm may have its own fixed polynomial bound. Tuples of bit strings use the prefix-free component encoding $s\mapsto1^{|s|}0s$; a finite list is encoded by its number of components in the same encoding, followed by its encoded components, with integers represented in binary without leading zeros except for zero itself. Any explicitly proved polynomial-time equivalent encoding is acceptable.
--
--   Use the [negligible-function convention](https://vaclavrozhon.github.io/atlas/definitions.html#crypto) in $\lambda$. A one-way function is a total deterministic polynomial-time function $f:\{0,1\}^{*}\to\{0,1\}^{*}$ such that, for every uniform classical PPT inverter $I$, the function $\Pr[\,|Y|=\lambda\ \land\ f(Y)=f(X)\,]$ is negligible, where $X$ is uniform on $\{0,1\}^{\lambda}$ and $Y=I(1^{\lambda},f(X))$. The probability includes the independent coins of $I$. A failure output or a string of the wrong length is an unsuccessful inversion; recovering any preimage of the stipulated length suffices. The function need not be injective or length preserving. Its program is public.
--
--   A candidate protocol consists of two uniform interactive machines $A,B$. On the common input $1^{\lambda}$, they start with independent private coins and no other secret or correlated input. They exchange finite classical bit strings through a noiseless public channel. Fix the conventional alternating-message execution, with $A$ first and empty messages permitted; public termination flags indicate when each machine has finished. A polynomial in $\lambda$, fixed for the protocol, bounds the combined computation, messages, message lengths, and execution length on every pair of honest random tapes. Both parties always terminate with strings $K_A,K_B\in\{0,1\}^{\lambda}$. The public transcript $T$ is the finite ordered list of messages with sender labels, message boundaries and termination flags, encoded as above. Private working tapes and private coins are not part of $T$. Communication occurs only through these messages; there is no additional timing channel. No trusted setup, preshared secret, correlated randomness, random oracle, quantum computation or quantum communication is permitted.
--
--   Correctness means that $\Pr[K_A\ne K_B]$ is negligible in $\lambda$, over independent honest coins. Passive secrecy means that for every uniform classical PPT algorithm $D$ outputting a bit, the advantage
--
--
--   $$
--   \left|\Pr[D(1^{\lambda},T,K_A)=1]-\Pr[D(1^{\lambda},T,U_{\lambda})=1]\right|
--   $$
--
--
--   is negligible, where each experiment runs the honest protocol and $U_{\lambda}$ is an independent uniform element of $\{0,1\}^{\lambda}$. The coins of $D$ are independent of all other randomness. Correctness makes the same requirement with $K_B$ equivalent. The eavesdropper sees the whole transcript and the public programs but does not modify messages. Its polynomial running time allows it to store the entire polynomial-length transcript: there is no extra storage bound. Negligibility is required eventually at all sufficiently large parameters, not just along a subsequence; its thresholds may depend on the adversary. The quantifier order is: if some $f$ satisfying one-wayness exists, then some single pair $(A,B)$ satisfying the resource bound, correctness and secrecy against every such $D$ exists. No uniform compiler from descriptions of functions to protocols, black-box interface, fixed number of rounds or perfect correctness is imposed.
--
--   Give a complete, mathematically correct proof checked in Lean of the stated existence implication or its logical negation. A positive answer must establish an unrelativized protocol satisfying all of the specified correctness, secrecy, uniformity and cost requirements from the one-way-function premise alone. A negative answer must establish that a one-way function exists and that no protocol in the stated class satisfies both correctness and secrecy. Failure of a particular protocol, an oracle separation, a restriction to black-box reductions, a result assuming perfect correctness, or an attack with polynomially many oracle queries but unbounded computation does not establish that negation. Additional unproved cryptographic assumptions and security only at infinitely many parameters do not settle the full target.
-- source:
--   TCS-7229, Key agreement from one-way functions, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7229. Russell Impagliazzo; Steven Rudich Limits on the Provable Consequences of One-Way Permutations, STOC 1989, pp. 44–61, DOI 10.1145/73007.73012. Read the author manuscript dated 28 May 1994, §§1–2 (pp. 1–4), Theorem 6.3 and Corollary 6.1 (p. 19); its numbering refers to that manuscript, not the proceedings pagination. https://www.cs.cmu.edu/~rudich/papers/oneway.ps. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Protocols.lean (Atlas500.B.tcs7229).

import Definitions.hex_55.hex_1d.Def_TCS500_B_Crypto

theorem TCS500.Atlas.TCS7229 :
    Atlas500.B.tcs7229 := by sorry

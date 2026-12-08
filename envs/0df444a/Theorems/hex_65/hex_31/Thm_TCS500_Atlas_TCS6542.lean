-- Prove2me | Theorems.hex_65.hex_31.Thm_TCS500_Atlas_TCS6542
-- name    : TCS500.Atlas.TCS6542
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:13.984317+00:00
-- url     : https://prove2.me/theorems/65318a0a-7214-561a-a016-5ff0cc1efeea
-- title:
--   Learning parity with noise in polynomial time (TCS-6542)
-- statement:
--   For every fixed rational $\eta\in(0,1/2)$, does there exist a uniform classical randomized polynomial-time algorithm that exactly recovers every hidden parity vector from independent uniform examples with independent label noise of rate $\eta$? More explicitly, is the following assertion true?
--
--   $$
--   \forall\eta\in\mathbb Q\cap(0,1/2)\ \exists A_\eta,\ C_\eta,k_\eta\in\mathbb N_{\ge1}\ \forall n\ge1\ \forall s\in\{0,1\}^n:\quad \Pr[A_\eta^{\operatorname{EX}_{n,s,\eta}}(1^n)=s]\ge\frac23,
--   $$
--
--    where every execution takes at most $C_\eta(n+1)^{k_\eta}$ bit-computation steps, including all example requests and output writing, and $\operatorname{EX}_{n,s,\eta}$ returns a fresh pair
--
--   $$
--    (a,b),\qquad a\sim U_n,\quad e\sim\operatorname{Bernoulli}(\eta),\quad b=\langle a,s\rangle\oplus e.
--   $$
--
--    All vectors, errors and machine coins are independent except for the displayed dependence of each label on its input and the same fixed secret. This retains the existing every-fixed-rate, every-secret search-LPN target.
--
--   The domain $\{0,1\}^n$ is the vector space $\mathbb F_2^n$, where addition is coordinatewise modulo two. The parity $\langle a,s\rangle=(\sum_{i=1}^n a_i s_i)\bmod2$ is the XOR of exactly those input coordinates where $s_i=1$; $\oplus$ denotes addition modulo two. $U_n$ is the uniform distribution giving each input vector probability $2^{-n}$, and $e\sim\operatorname{Bernoulli}(\eta)$ means $\Pr[e=1]=\eta$. The secret is arbitrary, fixed before the samples and coins are drawn, and unchanged throughout one execution. Each call returns an independent sample under that fixed secret, including a fresh error bit. The learner may decide when to request more samples based on its previous observations, but cannot choose $a$, observe the error bit, obtain a clean label, or query a coherent quantum example.
--
--   $A_\eta$ is one classical probabilistic multitape Turing machine using fair independent coins and the specified example oracle. It receives the dimension in unary. The fixed rational rate may be built into the machine; there is no promise that one common algorithm or common exponent works uniformly over rates approaching one half with $n$. The machine, positive integer constant $C_\eta$, and positive integer exponent $k_\eta$ are chosen before $n$ and $s$. They may depend on $\eta$, but have no length-dependent advice. All reading, storing, revisiting examples, computation and output bits are charged; the oracle’s internal sample generation is not charged, and one request costs at least one step. The worst-case bound holds for all possible example and coin histories, not just in expectation. Thus time, samples and stored bits are polynomially bounded, while unrestricted repeated access to stored data is allowed. No single-pass or small-memory constraint is imposed.
--
--   The output is exactly one $n$-bit vector $\widehat s$; malformed output is failure. Success means $\widehat s=s$, not merely low noisy-label error or an unspecified prediction advantage. The probability is over the entire training sample stream and learner randomness for each fixed secret, with no distributional promise on $s$. Neither $s$ nor the sample inputs are promised sparse. Fixed confidence $2/3$ is retained. The target is the existence of a polynomial-time search procedure, rather than the quantitative size of the best subexponential exponent or a numerical approximation requiring a precision convention.
--
--   Give a Lean-checked proof of the displayed assertion or its complete logical negation. A positive result must supply a machine and polynomial resource bound separately for every fixed rational noise rate, and prove exact recovery with the stated probability for every dimension and secret. A negative result must exhibit at least one fixed rational $\eta\in(0,1/2)$ for which every candidate machine and polynomial bound fail on some dimension and secret, either in the resource guarantee or in recovery probability. Hardness only for a rate depending on $n$, a restricted statistical-query or small-memory learner, sparse inputs, quantum examples, or under an unproved computational assumption is not the unconditional negation. Recovering a hypothesis with some advantage is sufficient only together with a proved conversion meeting the exact-secret criterion and the same polynomial-resource requirements.
-- source:
--   TCS-6542, Learning parity with noise in polynomial time, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6542. Avrim Blum; Adam Kalai; Hal Wasserman Noise-Tolerant Learning, the Parity Problem, and the Statistical Query Model, Journal of the ACM 50(4), 506–519, July; the 2016 directory is a hosting date, not publication year https://www.microsoft.com/en-us/research/wp-content/uploads/2016/11/2003-Noise-Tolerant_Learning.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Learning.lean (Atlas500.B.tcs6542).

import Definitions.hex_45.hex_56.Def_TCS500_B_Learning

theorem TCS500.Atlas.TCS6542 :
    Atlas500.B.tcs6542 := by sorry

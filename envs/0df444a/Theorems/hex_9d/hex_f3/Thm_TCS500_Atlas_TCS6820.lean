-- Prove2me | Theorems.hex_9d.hex_f3.Thm_TCS500_Atlas_TCS6820
-- name    : TCS500.Atlas.TCS6820
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:30.358485+00:00
-- url     : https://prove2.me/theorems/9df330f3-5f3d-5099-ae92-18940f3f2daf
-- title:
--   FP versus #P (TCS-6820)
-- statement:
--   Is every function in $\#\mathrm{P}$ computable exactly in deterministic polynomial time? With the numerical function convention defined below, the proposition is
--
--
--   $$
--   \#\mathrm{P}\subseteq\mathrm{FP}_{\mathbb N},
--   $$
--
--
--   equivalently $\#\mathrm{P}=\mathrm{FP}_{\mathbb N}$. Each function may have its own fixed machine and polynomial running-time bound. The output is the exact nonnegative integer in binary.
--
--   Write $\{0,1\}^*$ for all finite binary strings, including the empty string, and $|x|$ for their bit length. Natural numbers include zero. A polynomial witness bound is a fixed polynomial $p:\mathbb N\to\mathbb N$ with nonnegative integer coefficients; allowing any polynomial-time computable, polynomially bounded integer length gives the same class by unique zero padding. A verifier $V(x,y)$ is a fixed deterministic multitape Turing machine returning a bit on every pair of strings within polynomially many bit steps in $|x|+|y|$. The class $\#\mathrm{P}$ consists of the total functions
--
--
--   $$
--   f_{V,p}(x)=\left|\left\{y\in\{0,1\}^{p(|x|)}:V(x,y)=1\right\}\right|.
--   $$
--
--
--   Each distinct witness string is counted once. If several witnesses describe the same combinatorial object, their multiplicity is retained. The witness length is exactly the displayed length; shorter witnesses are not additionally counted. Equivalently, these functions count accepting paths of polynomial-time nondeterministic machines with binary choices and an explicit machine convention preserving path counts.
--
--   The class $\mathrm{FP}_{\mathbb N}$ consists of total functions from binary strings to nonnegative integers for which some deterministic multitape Turing machine outputs the canonical binary representation on every input $x$ within $C(|x|+1)^d$ bit steps. Here $C,d$ are fixed positive integers, the representation of zero is the single bit 0, and positive outputs have no leading zeros. All computation and output writing are charged. Machines have finite programs, no advice and no oracle. No error probability or approximation is allowed. The constants and program may depend on the function but never on the input. There is no requirement of a common exponent or a uniform compiler taking arbitrary verifiers as input.
--
--   Every $\#\mathrm{P}$ value is at most $2^{p(|x|)}$, so its binary representation has at most $p(|x|)+1$ bits. The question does not request output in unary, listing all witnesses, or a time bound polynomial in the value of the count. Conversely, if a numerical function has a polynomial-time exact algorithm, choose a polynomial $q$ longer than its output bit bound and accept a $q(|x|)$-bit witness precisely when its numerical value is smaller than $f(x)$. Exactly $f(x)$ witnesses are accepted. Thus $\mathrm{FP}_{\mathbb N}\subseteq\#\mathrm{P}$, which justifies writing equality rather than only the displayed inclusion. The source writes FP for this numerical interpretation of polynomial-time string functions.
--
--   For the comparisons below, $\mathrm{P}$ is the class of languages decided by deterministic machines in polynomial time, and $\mathrm{NP}$ consists of languages of the form $\{x:f_{V,p}(x)>0\}$. Use the shared definition of [PSPACE](https://vaclavrozhon.github.io/atlas/definitions.html#space). A polynomial-time Turing reduction to a numerical function may make adaptively chosen exact queries, charging query writing and answer processing, while receiving the binary answer from its oracle. Counting completeness mentioned below uses this convention unless a stronger count-preserving reduction is stated.
--
--   Give a complete mathematically correct proof checked in Lean of $\#\mathrm{P}\subseteq\mathrm{FP}_{\mathbb N}$, or of its logical negation. An affirmative proof must supply existence of an exact uniform polynomial-time machine for every fixed verifier and witness bound; it suffices to solve an appropriately proved counting-complete problem exactly in polynomial time. A negative proof must establish a $\#\mathrm{P}$ function admitting no such machine. A conditional separation assuming $\mathrm{P}\ne\mathrm{NP}$, a lower bound for one restricted algorithm, or an efficient relative approximation does not by itself settle the unconditional proposition. Computing only whether the count is zero is also insufficient.
-- source:
--   TCS-6820, FP versus #P, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6820. Sanjeev Arora; Boaz Barak Computational Complexity: A Modern Approach, Internet draft dated 8 January 2007, §9.1 printed p. 9.2 (172), Definition 9.2 and the following open question; §9.2 counting completeness. This is the draft of the book published in 2009. https://theory.cs.princeton.edu/complexity/book.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Machines.lean (Atlas500.GroupC.TCS6820).

import Definitions.hex_30.hex_ef.Def_TCS500_C_Machines

theorem TCS500.Atlas.TCS6820 :
    Atlas500.GroupC.TCS6820 := by sorry

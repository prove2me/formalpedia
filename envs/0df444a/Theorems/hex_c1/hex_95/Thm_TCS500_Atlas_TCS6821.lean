-- Prove2me | Theorems.hex_c1.hex_95.Thm_TCS500_Atlas_TCS6821
-- name    : TCS500.Atlas.TCS6821
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:34.447572+00:00
-- url     : https://prove2.me/theorems/c195c3e1-0b7a-51a9-a4dd-034cf3006fa9
-- title:
--   FP = #P from \(\mathrm{P} = \mathrm{NP}\) (TCS-6821)
-- statement:
--   Does the following implication hold for ordinary uniform Turing computation?
--
--
--   $$
--   \mathrm{P}=\mathrm{NP}\quad\Longrightarrow\quad\#\mathrm{P}\subseteq\mathrm{FP}_{\mathbb N}.
--   $$
--
--
--   The conclusion means exact deterministic polynomial-time computation of every polynomially verifiable witness count, output as a binary nonnegative integer. Since $\mathrm{FP}_{\mathbb N}\subseteq\#\mathrm{P}$ holds unconditionally, the conclusion is also written $\#\mathrm{P}=\mathrm{FP}_{\mathbb N}$.
--
--   All language inputs are finite binary strings, of bit length $n=|x|$. A deterministic polynomial-time machine has a finite program and halts on every input within $C(n+1)^d$ steps of a multitape Turing machine, for fixed positive integers $C,d$. Each tape read, write and head move is charged; writing an output is part of the bound. There is no advice, randomness or oracle. The program and constants may depend on the fixed problem, but not on the input. A language belongs to $\mathrm{P}$ when such a machine outputs its exact membership bit.
--
--   For a fixed polynomial $p:\mathbb N\to\mathbb N$ with nonnegative integer coefficients and a deterministic verifier $V(x,y)$ running in time polynomial in $|x|+|y|$, put
--
--
--   $$
--   W_{V,p}(x)=\{y\in\{0,1\}^{p(|x|)}:V(x,y)=1\},\qquad f_{V,p}(x)=|W_{V,p}(x)|.
--   $$
--
--
--   The class $\mathrm{NP}$ consists of languages $\{x:W_{V,p}(x)\ne\varnothing\}$. The class $\#\mathrm{P}$ consists of the total numerical functions $f_{V,p}$. The verifier is required to halt on every pair of binary strings. Witnesses have exactly the specified length; each distinct witness string contributes one, even when several describe the same object. The hypothesis $\mathrm{P}=\mathrm{NP}$ asserts equality of these language classes, with a separate polynomial-time decider permitted for each language.
--
--   The class $\mathrm{FP}_{\mathbb N}$ consists of total functions from binary strings to $\mathbb N=\{0,1,2,\ldots\}$ computed by deterministic polynomial-time machines under the same bit-cost convention. The output is the exact binary integer, with 0 represented by a single zero and no leading zeros for positive integers. Every $\#\mathrm{P}$ function satisfies $f_{V,p}(x)\leq2^{p(n)}$, so polynomially many output bits suffice. Conversely, a polynomial-time numerical function is in $\#\mathrm{P}$: choose a fixed polynomial witness length longer than its output bound, regard witnesses as binary integers, and accept exactly those smaller than its value. This explains the numerical FP equality convention in the source.
--
--   In the conclusion the quantifiers are $\forall V,p\ \exists M,C,d\ \forall x$: one exact counting program for every fixed witness-counting function. No common exponent or effective transformation from arbitrary existence deciders to counting machines is required. The proposition is an implication about these unrelativized classes. It does not assert that P = NP actually holds, introduce access to a SAT oracle, or restrict the algorithms to a specified proof technique.
--
--   The logical negation of the target is $\mathrm{P}=\mathrm{NP}$ together with $\#\mathrm{P}\not\subseteq\mathrm{FP}_{\mathbb N}$. In particular, a proof of $\mathrm{P}\ne\mathrm{NP}$ would prove the implication through its false antecedent, not refute it. Here and below exact computation differs from relative approximation: an approximation $a$ with parameter $0<\varepsilon<1$ need only satisfy $|a-f(x)|\leq\varepsilon f(x)$, which forces $a=0$ when the count is zero.
--
--   Give a complete mathematically correct proof checked in Lean of the displayed implication, or of its logical negation. A direct affirmative proof may assume $\mathrm{P}=\mathrm{NP}$ and derive an exact deterministic polynomial-time counting machine for every fixed verifier; a proof of $\mathrm{P}\ne\mathrm{NP}$ also settles the literal implication affirmatively. A negative answer must establish both $\mathrm{P}=\mathrm{NP}$ and a $\#\mathrm{P}$ function outside numerical FP. An oracle-relative counterexample, a limitation of one proposed reduction, or an error in a claimed affirmative proof does not establish that negation. Approximation, finding a single witness and time polynomial in the numerical count do not meet the exact-computation conclusion.
-- source:
--   TCS-6821, FP = #P from \(\mathrm{P} = \mathrm{NP}\), formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6821. Sanjeev Arora; Boaz Barak Computational Complexity: A Modern Approach, January 2007 Internet draft, §9.1 printed p. 9.2 (172); §9.4 and Exercise 6, printed pp. 9.15–9.16 (185–186), explicitly distinguish approximation from the open exact-counting implication. https://theory.cs.princeton.edu/complexity/book.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Machines.lean (Atlas500.GroupC.TCS6821).

import Definitions.hex_30.hex_ef.Def_TCS500_C_Machines

theorem TCS500.Atlas.TCS6821 :
    Atlas500.GroupC.TCS6821 := by sorry

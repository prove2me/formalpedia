-- Prove2me | Theorems.hex_bf.hex_7e.Thm_TCS500_Atlas_TCS1005
-- name    : TCS500.Atlas.TCS1005
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:05.533431+00:00
-- url     : https://prove2.me/theorems/bf7e8866-1d57-569c-a757-121b773effca
-- title:
--   Unconditional subexponential simulation of BPP (TCS-1005)
-- statement:
--   Is $\mathrm{BPP}\subseteq\mathrm{SUBEXP}$ unconditionally? Here the subexponential class is the intersection
--
--
--   $$
--   \mathrm{SUBEXP}=\bigcap_{k\ge1}\mathrm{DTIME}\!\left(2^{n^{1/k}}\right).
--   $$
--
--
--   Thus, for every language $L\subseteq\{0,1\}^{*}$ decidable with two-sided bounded error in randomized polynomial time, and for every integer $k\ge1$, must there exist a deterministic algorithm deciding $L$ on every input in time $O(2^{n^{1/k}})$? The algorithm and the constant in its time bound may depend on $L,k$. The target selects the subexponential question in the source's Open Problem 3.4; its separate quasipolynomial-time question is stronger.
--
--   A language is a set of finite binary strings. An algorithm decides $L$ if it halts and outputs one exactly on inputs in $L$, and zero on all other inputs. Use uniform multitape Turing machines with finite descriptions independent of input length. One transition costs one time unit. A randomized machine may additionally request independent unbiased bits, at unit cost per bit. It has no advice, oracle or preprocessing that depends on input length without being computed by the machine.
--
--   Membership in $\mathrm{BPP}$ means that there are such a randomized machine $M$ and constants $a,C\ge1$ with worst-case runtime at most $C(n+1)^a$ on every length-$n$ input and every random tape, and with
--
--
--   $$
--   x\in L\Rightarrow\Pr[M(x)=1]\ge2/3,\qquad x\notin L\Rightarrow\Pr[M(x)=1]\le1/3.
--   $$
--
--
--   This is a class of total decision problems. The acceptance-probability gap holds on every input; it is not a promise that an external user must supply.
--
--   The notation $L\in\mathrm{DTIME}(2^{n^{1/k}})$ means that a deterministic machine decides $L$ and has worst-case runtime at most $C_k\lceil2^{n^{1/k}}\rceil$ for all sufficiently large $n$, for some fixed $C_k$. All finitely many smaller inputs must also be decided correctly and with termination. Requiring every integer $k$ is equivalent to requiring time $O(2^{n^\varepsilon})$ for every fixed real $\varepsilon>0$. The machine is allowed to change with the exponent; an effective compiler taking $M,k$ and producing the simulator is not an additional requirement.
--
--   This definition of SUBEXP is the source's intersection of subpower-exponential time classes. A single $2^{o(n)}$-time bound, such as $2^{n/\log n}$, need not meet it. Likewise, correctness only on most inputs, or on infinitely many input lengths, is insufficient. The simulator must decide the same language exactly on all strings.
--
--   Give a complete mathematically correct Lean-checked proof of the inclusion or its negation. A positive proof must cover every BPP language and every fixed exponent $1/k$, without a hardness assumption, oracle or advice. A negative proof must establish a language in BPP that is outside one of the deterministic time classes in the displayed intersection. A conditional simulation, a simulation for a particular randomized problem, or a heuristic correct on almost all inputs does not settle the question.
-- source:
--   TCS-1005, Unconditional subexponential simulation of BPP, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-1005. Salil P. Vadhan Pseudorandomness, Definition 3.1, Propositions 3.2–3.3 and Open Problem 3.4; Section 7 gives hardness-versus-randomness results and their assumptions. https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Machines.lean (Atlas500.GroupC.TCS1005).

import Definitions.hex_30.hex_ef.Def_TCS500_C_Machines

theorem TCS500.Atlas.TCS1005 :
    Atlas500.GroupC.TCS1005 := by sorry

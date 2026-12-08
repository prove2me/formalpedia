-- Prove2me | Theorems.hex_86.hex_13.Thm_TCS500_Atlas_TCS5358
-- name    : TCS500.Atlas.TCS5358
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:08.954943+00:00
-- url     : https://prove2.me/theorems/8613f4f3-7353-5919-8d34-182c24dd6b11
-- title:
--   Polynomial-time distribution-free PAC learning of DNF (TCS-5358)
-- statement:
--   Does there exist one uniform classical randomized learner $A$ and absolute positive integers $a,d$ such that the following holds for every pair of integers $n,s\ge1$, every Boolean function $f:\{0,1\}^n\to\{0,1\}$ representable by a DNF with at most $s$ terms, every probability distribution $D$ on $\{0,1\}^n$, and every pair of integers $t,b\ge2$? Given only $(n,s,t,b)$ and access to independent labeled examples $(x,f(x))$ with $x\sim D$, the learner halts within
--
--
--   $$
--   a(n+s+t+b+1)^d
--   $$
--
--
--   steps on every run and outputs an explicitly encoded deterministic Boolean circuit $h$ on $n$ inputs such that
--
--
--   $$
--   \Pr\!\left[\sum_{x\in\{0,1\}^n}D(x)\,\mathbf 1[h(x)\ne f(x)]\le\frac1t\right]\ge1-2^{-b}?
--   $$
--
--
--   The outer probability includes the learner’s coins and sampled examples. Membership queries, equivalence queries and descriptions of $f$ or $D$ are not supplied. The output need not be a DNF; it must be an efficiently evaluable circuit as defined below.
--
--   A literal is a variable $x_i$ or its negation, $1\le i\le n$. A term is the conjunction of a subset of literals with at most one sign for each variable; the empty conjunction equals $1$. A disjunctive normal form (DNF) is the disjunction of finitely many terms; the disjunction with no terms equals $0$. Contradictory terms may be removed and repeated literals or terms ignored without increasing size. The size bound $s$ counts terms, each of arbitrary width at most $n$. The learner receives an upper bound $s$, not a representation or a promise that the minimum DNF has exactly $s$ terms. Both negated and unnegated literals are allowed.
--
--   The learner is a probabilistic multitape Turing machine with a fixed finite program and unit-cost transitions. The integer parameters are in canonical binary notation with separators. The runtime is polynomial in their displayed values, not merely their encoding lengths. Apart from the example oracle, it has no oracle or advice and performs no quantum operations. Reading parameters, processing samples, generating random bits, storing data, arithmetic and writing the entire hypothesis all count toward the same worst-case time bound. Internal random bits are independent unbiased coins, independent of the example stream.
--
--   Each example-oracle request returns a fresh independent pair $(x,f(x))$ from the same fixed $D$ and target $f$. The learner can choose when to request or reuse an obtained example, but cannot choose or condition the next sampled point. Transferring its $n+1$ bits costs $n+1$ steps, and subsequent processing is also charged. One may equivalently supply an infinite independent example stream and charge for each read example. All answers are noiseless. The algorithm receives neither point probabilities nor a sampling program for $D$. The distribution is an arbitrary assignment of nonnegative real masses summing to one on the finite Boolean cube; no product structure, uniformity, smoothness or efficient samplability is promised. Thus finite exact sampling is an idealized access model, and the cost of implementing a sampler for $D$ is not part of the learning task.
--
--   A hypothesis is a finite acyclic Boolean circuit with input wires $x_1,\ldots,x_n$, constants $0,1$, binary AND/OR gates, unary NOT gates and one designated output wire. It is encoded by its full topologically ordered gate list, gate types and binary indices of preceding wires, with separators, followed by the output index. The output is always valid circuit syntax. The number of written bits is bounded by the learner’s runtime; evaluation on any new $n$-bit input uses ordinary deterministic circuit evaluation, with time polynomial in $n$ and the written circuit length. It uses no example oracle, target oracle or new randomness. A circuit that only describes a procedure for generating a much larger circuit is not an explicit output in this convention. No abstention output is allowed at prediction time.
--
--   The inner sum is the prediction error on a fresh point drawn from $D$. The outer probability is over the finite sample/coin experiment bounded by the clock. The guarantee is required separately for every fixed $f,D,n,s,t,b$; the same program and constants must work for all of them. No worst-case correctness on every point is required. With $\varepsilon=1/t$ and $\delta=2^{-b}$, the requirement is the usual polynomial dependence on $n,s,1/\varepsilon,\log(1/\delta)$. Other $0<\varepsilon,\delta<1$ are covered by rounding to reciprocal-integer accuracy and dyadic confidence at least as strong as requested. These encodings retain the original PAC target without an input representation for arbitrary real numbers.
--
--   Give a complete mathematically correct proof checked in Lean of the existence proposition or its full logical negation. An affirmative proof must specify one learner and universal polynomial bound, establish valid explicit circuit output and the all-run time bound, and prove the stated error/confidence inequality for every target, distribution and parameter choice. A negative proof must rule out every uniform learner and every fixed polynomial bound in this model. It must cover arbitrary circuit hypotheses, not only proper learners that return DNFs or a restricted algorithm class. A conditional lower bound whose computational assumption is left unproved, an algorithm with membership queries, a guarantee only for a special distribution or constant number of terms, and a superpolynomial runtime do not establish either full answer.
-- source:
--   TCS-5358, Polynomial-time distribution-free PAC learning of DNF, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-5358. Vitaly Feldman Learning DNF Expressions from Fourier Spectrum, Full COLT PDF abstract and Section 1 introduction read; original distribution-free random-example question is in the opening paragraph. Uniform/product, smoothed and membership-query results are distinguished https://proceedings.mlr.press/v23/feldman12b.html. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Learning.lean (Atlas500.B.tcs5358).

import Definitions.hex_45.hex_56.Def_TCS500_B_Learning

theorem TCS500.Atlas.TCS5358 :
    Atlas500.B.tcs5358 := by sorry

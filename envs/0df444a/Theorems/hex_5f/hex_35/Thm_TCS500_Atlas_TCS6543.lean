-- Prove2me | Theorems.hex_5f.hex_35.Thm_TCS500_Atlas_TCS6543
-- name    : TCS500.Atlas.TCS6543
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:19.950353+00:00
-- url     : https://prove2.me/theorems/5f35cf1c-a5bf-5d18-a982-3487a10d490f
-- title:
--   Learning Boolean juntas from uniform random examples (TCS-6543)
-- statement:
--   Does there exist one uniform classical randomized learner $A$ and universal positive integers $B,C$ such that every Boolean $k$-junta on $n$ variables can be learned from independent uniform noiseless examples in time polynomial in $n,2^k$ and inverse error? Explicitly, for all integers $n\ge1$, $0\le k\le n$, $t\ge3$, and every $k$-junta $f:\{0,1\}^n\to\{0,1\}$, the learner receives $1^n,1^k,1^t$ and an independent-example oracle $\operatorname{EX}_f$. Every execution takes at most $B(n+2^k+t)^C$ steps and outputs an ordinary Boolean circuit $h$ for which
--
--   $$
--   \Pr_{A,\,\operatorname{EX}_f}\left[\Pr_{x\sim U_n}[h(x)\ne f(x)]\le\frac1t\right]\ge\frac23.
--   $$
--
--    The exponent $C$, constant $B$ and machine are independent of $n,k,t,f$. This preserves the existing full $\operatorname{poly}(n,2^k,1/\varepsilon)$ target; it is not merely a separate polynomial-time statement for every fixed $k$.
--
--   Write $[n]=\{1,\ldots,n\}$. A $k$-junta is a Boolean function for which there exist an unknown subset $S=\{i_1<\cdots<i_r\}\subseteq[n]$, $r\le k$, and an arbitrary Boolean table $g:\{0,1\}^r\to\{0,1\}$ such that
--
--   $$
--   f(x)=g(x_{i_1},\ldots,x_{i_r})\quad\text{for all }x\in\{0,1\}^n.
--   $$
--
--    Neither $S$ nor $g$ is given to the learner. No monotonicity, sparsity of the truth table or lower bound on variable influence is assumed. For $k=0$, the class consists of the two constant functions, using the unique empty input to $g$. The public $k$ is only an upper bound on the number of relevant coordinates; it need not be the minimal support size.
--
--   $U_n$ gives each binary vector probability $2^{-n}$. Each call to $\operatorname{EX}_f$ supplies a new pair $(x,f(x))$ with $x\sim U_n$, independent of all previous draws and the learner’s fair random coins. The unknown target is fixed before the data are drawn. The learner can request further independent examples adaptively, but cannot choose their inputs, obtain membership-query labels, or request coupled or neighboring examples. Labels are exact noiseless bits. The outer probability measures confidence over the complete learning execution; the inner probability is zero-one prediction error on a fresh independent input. Reciprocals of positive integers suffice to represent arbitrary desired positive error tolerances up to polynomial rounding overhead. The fixed confidence is $2/3$.
--
--   The output is a finite acyclic ordinary Boolean circuit on the $n$ input bits, using two-input AND/OR gates, one-input NOT gates and constants with a fixed effective binary encoding. It may depend on all coordinates and need not itself be a $k$-junta; this is improper learning. It is evaluated without the training oracle and with no stored target-dependent state other than its output description. The learner is a probabilistic multitape Turing machine, with no advice, receiving the displayed public integers in unary. All example reading, computation, stored-data access, fair random bits and output writing count in the worst-case bit-time bound, which also bounds the number of example requests and output length. The example generator’s internal sampling cost is not charged. Circuit evaluation is polynomial in the written circuit size under this encoding. Repeated access to stored examples and any polynomial amount of memory within the time bound are allowed. The requirement is predictive approximation; it does not require identifying the exact relevant set, giving a minimum representation or recovering every truth-table entry.
--
--   Polynomial dependence on $2^k$ permits an exponential dependence on the number of relevant variables, since an arbitrary $k$-bit table already has $2^k$ entries. It excludes a degree of $n$ that grows with $k$. For every fixed $c>0$, the displayed guarantee would in particular be polynomial in $n,t$ for all $k\le c\log_2 n$; an algorithm that only handles each constant $k$ with its own exponent need not satisfy it. The accuracy target is the explicitly bounded rational error $1/t$; the problem asks for exact existence of the learner and universal exponent rather than a numerical optimal value.
--
--   Give a Lean-checked proof that such $A,B,C$ exist, or prove the complete negation: for every proposed uniform machine and universal constants, some allowed $n,k,t,f$ violates the worst-case resource bound, finite hypothesis condition or the stated PAC probability. A positive answer must handle all Boolean junta tables and all support sizes up to $n$ with one exponent independent of $k$. A learner using membership queries, correlated random-walk examples, a randomly perturbed marginal distribution, or only monotone targets does not meet the specified interface. A statistical-query, limited-memory or specified-neural-training lower bound does not exclude every allowed machine. Conditional cryptographic hardness must retain its unproved premise and is not the unconditional negation. Neither exact support recovery nor a prescribed proper output is an additional obligation.
-- source:
--   TCS-6543, Learning Boolean juntas from uniform random examples, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6543. Elchanan Mossel; Ryan O’Donnell; Rocco A. Servedio Learning functions of k relevant variables; author manuscript titled Learning juntas, Journal of Computer and System Sciences 69(3), 421–434; manuscript Sections 1–2 and 5 define uniform-example learning and contrast membership and statistical queries https://www.cs.cmu.edu/~odonnell/papers/juntas.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Learning.lean (Atlas500.B.tcs6543).

import Definitions.hex_45.hex_56.Def_TCS500_B_Learning

theorem TCS500.Atlas.TCS6543 :
    Atlas500.B.tcs6543 := by sorry

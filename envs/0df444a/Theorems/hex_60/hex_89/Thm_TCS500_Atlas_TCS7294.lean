-- Prove2me | Theorems.hex_60.hex_89.Thm_TCS500_Atlas_TCS7294
-- name    : TCS500.Atlas.TCS7294
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:50:09.275492+00:00
-- url     : https://prove2.me/theorems/6089187d-cb5e-51ae-9592-9462866f63cf
-- title:
--   Learning decision trees from uniform random examples in polynomial time (TCS-7294)
-- statement:
--   Does there exist one uniform classical randomized learner $A$ and universal positive integers $B,C$ such that, for every $n,s\ge1$, $t\ge3$, and every Boolean function $f:\{0,1\}^n\to\{0,1\}$ represented by a decision tree with at most $s$ nodes, $A$, given $1^n,1^s,1^t$ and independent uniform examples labeled by $f$, runs on every execution for at most $B(n+s+t)^C$ steps and outputs a Boolean circuit $h$ satisfying
--
--   $$
--   \Pr_{A,\,\mathrm{examples}}\left[\Pr_{x\sim U_n}[h(x)\ne f(x)]\le\frac1t\right]\ge\frac23?
--   $$
--
--    The hypothesis may be an arbitrary efficiently evaluable circuit. The target remains the previously selected polynomial-time sample-only uniform-PAC question; reciprocal-integer error $\varepsilon=1/t$ makes the accuracy encoding explicit.
--
--   A Boolean decision tree is a finite rooted binary tree. Each internal node is labeled by a coordinate index in $[n]=\{1,\ldots,n\}$ and has two children, with outgoing edges labeled zero and one; each leaf is labeled by an output bit. On input $x$, evaluation follows the edge specified by the queried bit at each internal node until it reaches a leaf, whose bit is the output. Coordinates may occur repeatedly and there is no depth, monotonicity, balance, or randomness promise on the hidden tree. Size counts all nodes, as in the existing card. A full branching binary tree with $\ell$ leaves has $2\ell-1$ nodes, so the leaf-count convention used by the backdoor-defense source changes this polynomial-size question only by a constant factor. The size bound and input dimension are public; the target tree, its structure and its node labels are not supplied.
--
--   $U_n$ is uniform on $\{0,1\}^n$. Each example request yields a fresh independent $(x,f(x))$, $x\sim U_n$, under one fixed target. Labels are exact and noiseless. Requests may be scheduled adaptively, but the learner cannot choose the input to be labeled or require correlations between successive inputs. In particular, there is no membership oracle, equivalence oracle or free access to the tree representation. The learner uses independent fair random bits and no length-dependent advice. Its guarantee is required for every target tree, rather than for a random tree or a randomly perturbed input distribution. The outer probability is confidence over the training draws and internal coins; the inner error probability concerns a fresh independent uniform input.
--
--   An output hypothesis is a finite acyclic circuit on the same $n$ bits, using two-input AND/OR, one-input NOT and constant gates in a fixed effective binary encoding. It need not be a tree or have size at most $s$. The output is evaluated without further samples, the hidden target or any unreported target-dependent state. This is improper predictive learning, not exact tree identification or minimum-size reconstruction. The learner is a probabilistic multitape Turing machine with unary public parameters; every bit operation, request, example read, stored-data access, random bit and output bit is counted. One fixed worst-case bound applies across all parameters and sample histories; the same bound also limits sample count and output length. Circuit evaluation takes polynomial time in the written circuit size. The example source’s internal sampling cost is not charged. Unlimited computation on polynomially many examples does not meet the requirement.
--
--   The error parameter ranges over $1/t$, $t\ge3$. For any desired real $\varepsilon\in(0,1)$, choosing $t=\max\{3,\lceil1/\varepsilon\rceil\}$ yields error at most $\varepsilon$ with only polynomial dependence on $1/\varepsilon$. Thus this encoding retains the ordinary arbitrary-accuracy learning target without treating an arbitrarily long rational spelling as a constant-cost input. Fixed confidence $2/3$ is retained. The universal polynomial has no degree depending on $s$, tree depth, the particular target or the accuracy parameter. The problem is a yes/no existence statement; there is no unspecified numerical optimization precision.
--
--   Prove in Lean that the stated uniform learner and universal polynomial bound exist, or prove their logical negation: every proposed machine and constants fail for some allowed dimension, size, accuracy and target, in either the worst-case resource guarantee or the PAC success condition. A positive answer must use only independent uniform labeled examples and cover every target tree. Proper-learning hardness, minimum-consistent-tree hardness, or a lower bound for one greedy heuristic does not rule out the allowed arbitrary circuit output. A result under an unproved computational assumption proves only the corresponding conditional negation. Membership-query learning, random-tree learning, smoothed-distribution learning and correlated-example algorithms have different access or target promises and are not accepted as a resolution of the displayed statement.
-- source:
--   TCS-7294, Learning decision trees from uniform random examples in polynomial time, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7294. Adam Tauman Kalai; Shang-Hua Teng Decision trees are PAC-learnable from most product distributions: a smoothed analysis, arXiv:0812.0933, December 2008; §1.1 uniform-PAC and improper hypotheses; §1.2 Theorem 1 gives high probability over a nonzero perturbation of product-distribution means https://arxiv.org/abs/0812.0933. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Learning.lean (Atlas500.B.tcs7294).

import Definitions.hex_45.hex_56.Def_TCS500_B_Learning

theorem TCS500.Atlas.TCS7294 :
    Atlas500.B.tcs7294 := by sorry

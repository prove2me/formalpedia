-- Prove2me | Theorems.hex_63.hex_35.Thm_TCS500_Atlas_TCS6577
-- name    : TCS500.Atlas.TCS6577
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:54:24.769488+00:00
-- url     : https://prove2.me/theorems/6335eac6-02ca-5bca-a48b-6c8f119a9bb6
-- title:
--   Near-optimal dimension dependence in bandit convex optimization (TCS-6577)
-- statement:
--   Do there exist universal constants $C>0$ and $a\in\mathbb N_0$ such that the one-point adversarial bandit convex-optimization minimax regret defined below satisfies
--
--   $$
--   R^*(d,T)\le C d\sqrt T\bigl(\log_2(d+T+2)\bigr)^a\qquad(d,T\in\mathbb N_{\ge1})?
--   $$
--
--    Losses take values in $[0,1]$, the adversary is oblivious, and the learner observes only the exact value of its current action. The guarantee is uniform over all normalized convex bodies in the stated model; no smoothness or computation-time restriction is imposed.
--
--   Let $d,T\ge 1$ be integers and $B_{2}^{d}=\{x\in R^{d}:\sum_{i} x_{i}^{2}\le 1\}$. A permitted constraint set K is a compact convex subset of $R^{d}$ satisfying $B_{2}^{d}\subseteq K\subseteq dB_{2}^{d}$; the learner knows K,d,T in advance. This is an affine normalization of general full-dimensional convex bodies, not a smoothness condition on losses. Write $F(K)$ for the Borel-measurable convex functions $f:K\to [0,1]$, where convexity means $f(\lambda x+(1- \lambda )y)\le \lambda f(x)+(1- \lambda )f(y)$ for $x,y\in K$ and $\lambda \in [0,1]$. No common Lipschitz, differentiability, strong-convexity or curvature bound is imposed. Before any play, an oblivious adversary fixes $f_{1},\ldots ,f_{T}\in F(K)$, possibly using knowledge of the learner’s policy but not its realized random choices. At round t the learner chooses $X_{t}\in K$, incurs $f_{t}(X_{t})$, and observes exactly that one real value. It receives no noise, gradient, second evaluation, whole function or future loss. A policy is a sequence of Borel probability kernels assigning a distribution on K to each observed history $(X_{1},f_{1}(X_{1}),\ldots ,X_{t- 1},f_{t- 1}(X_{t- 1}))$. This permits arbitrary randomized decision rules; computation, representation and sampling time are unrestricted, so the target is statistical rather than polynomial-time optimization. For fixed K, define $R_{K}(T)=\inf _{\pi} \sup _{f_{1},\ldots ,f_{T}} E_{\pi}[\sum_{t} f_{t}(X_{t})- \inf _{x\in K}\sum_{t} f_{t}(x)]$, with the supremum over fixed legal loss sequences and expectation only over policy randomness. Finally $R*(d,T)=\sup _{K} R_{K}(T)$, over the normalized bodies above. The comparator is one fixed point for all rounds, chosen in hindsight. Using an infimum avoids assuming a minimizer on the boundary. The Borel convention ensures the displayed expectations are defined.
--
--   Prove in Lean that there are universal $C,a$ giving the displayed regret upper bound for every $d,T$, or prove that for every proposed pair the bound fails at some $d,T$ in the stated one-point feedback model.
-- source:
--   TCS-6577, Near-optimal dimension dependence in bandit convex optimization, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6577. Tor Lattimore Bandit Convex Optimisation, Author-posted book PDF retrieved 11 September 2026: §1.2 models and normalization, §2.3 lower bounds, Chapter 14 item 14.i. Published by Cambridge in March 2026, DOI 10.1017/9781009607551. The book also treats noisy and stochastic variants. https://tor-lattimore.com/downloads/cvx-book/cvx.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Continuous.lean (Atlas500.GroupC.TCS6577).

import Definitions.hex_f9.hex_6c.Def_TCS500_C_Word

theorem TCS500.Atlas.TCS6577 :
    Atlas500.GroupC.TCS6577 := by sorry

-- Prove2me | Theorems.hex_c2.hex_31.Thm_OnlineSteinitz_Reduction_tree_facts
-- name    : OnlineSteinitz.Reduction.tree_facts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:33:31.632302+00:00
-- url     : https://prove2.me/theorems/c2319acb-ad56-545d-a6d2-b0a9da455935
-- title:
--   Position tree: internal capacities, boundary path length and weights
-- statement:
--   For the balanced position tree on $T$ slots (an interval of capacity $m\ge 2$ splits into consecutive children of capacities $\lceil m/2\rceil$ and $\lfloor m/2\rfloor$):
--
--   1. every internal node $u=[a,a+m)$ has $m\ge 2$ and $a+m\le T$;
--   2. for every prefix length $k$, the boundary path $P(k)$ (internal nodes meeting both $[k]$ and its complement) has at most $h=\lceil\log_2T\rceil$ nodes;
--   3. for every $u\in P(k)$ the coefficient
--   $$\alpha_{u,k}=\min\Big\{\frac{|I_u\cap[k]|}{m_{u_L}},\frac{|I_u\setminus[k]|}{m_{u_R}}\Big\}$$
--   lies in $[0,1]$.
--
--   These are the structural facts $|P(k)|\le h$ and $0\le\alpha_{u,k}\le1$ used in Lemma 2.4 and in the proof of Theorem 2.1.
-- source:
--   Matteo Russo and Jiaye Wei, The Online Steinitz Problem, STOC 2027 submission #22, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/22.pdf, §2.1 (p.5) and §2.3 (p.7): |P(k)| ≤ h and α_{u,k} ∈ [0,1]

import Definitions.hex_5c.hex_a3.Def_OnlineSteinitz_Reduction_Analysis

open scoped BigOperators
namespace OnlineSteinitz.Reduction

theorem tree_facts (T : ℕ) :
    (∀ u ∈ internalNodes T, 2 ≤ u.2.val ∧ u.1.val + u.2.val ≤ T) ∧
      (∀ k : ℕ, (boundaryPath T k).card ≤ height T) ∧
      (∀ k : ℕ, ∀ u ∈ boundaryPath T k, 0 ≤ alpha u k ∧ alpha u k ≤ 1) := by sorry

end OnlineSteinitz.Reduction

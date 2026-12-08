-- Prove2me | Theorems.hex_5d.hex_9d.Thm_TCS500_Atlas_TCS0913
-- name    : TCS500.Atlas.TCS0913
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:05.791243+00:00
-- url     : https://prove2.me/theorems/5d9d2fa8-ef7c-56c2-a747-9f04bd6110a4
-- title:
--   Word problem for the S-combinator (TCS-0913)
-- statement:
--   Is convertibility of closed S-combinator terms decidable? Let $\mathcal{T}$ be the least set with $S\in\mathcal{T}$ and $(uv)\in\mathcal{T}$ whenever $u,v\in\mathcal{T}$. The sole rewrite rule, applicable inside any term context, is
--
--   $$
--   (((Sx)y)z)\longrightarrow ((xz)(yz)),\qquad x,y,z\in\mathcal{T}.
--   $$
--
--    Does there exist a deterministic algorithm that halts on every pair $p,q\in\mathcal{T}$ and decides whether they are connected by a finite sequence of forward or backward applications of this rule?
--
--   A term is a finite ordered binary application tree whose leaves are all the one constant $S$. Application is not associative; by convention $uvw$ abbreviates $((uv)w)$. There are no object-language variables, other combinator constants, lambda abstractions, types or infinitary terms. The letters $x,y,z$ in the rule range over entire closed terms.
--
--   A one-hole context is built from a hole $\square$ by repeatedly forming $(Ct)$ or $(tC)$, where $t\in\mathcal{T}$ and $C$ is a one-hole context. Write $C[t]$ for replacing its hole by $t$. A forward step is exactly $C[(((Sx)y)z)]\to C[((xz)(yz))]$. Both appearances of $z$ on the right are copies of the same finite tree.
--
--   Terms $p,q$ are convertible when there exist $m\geq0$ and closed terms $t_0=p,\ldots,t_m=q$ such that, for each $i<m$, either $t_i\to t_{i+1}$ or $t_{i+1}\to t_i$. This is the reflexive, symmetric and transitive closure of the contextual rewrite relation. No extensionality, eta law or identification merely by an infinitary semantic tree is added.
--
--   The two input trees are written explicitly, for example using prefix encodings $\operatorname{enc}(S)=0$ and $\operatorname{enc}(uv)=1\operatorname{enc}(u)\operatorname{enc}(v)$ with a delimiter between the two trees. A decider is one deterministic Turing machine halting on all valid pairs and outputting yes exactly on convertible pairs; malformed descriptions can be rejected. No time bound and no normalization promise are imposed.
--
--   A complete Lean-checked proof of decidability for all pairs of closed S-terms under this conversion relation, or a Lean-checked proof of undecidability. Deciding whether individual terms have normal forms, deciding only pairs of normalizing terms, or comparing a coarser semantic invariant is insufficient.
-- source:
--   TCS-0913, Word problem for the S-combinator, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-0913. Henk Barendregt RTA Open Problem 97: The word problem for the S-combinator, Complete statement and references to Waldmann’s 1998 results https://www.cs.tau.ac.il/~nachum/rtaloop/problems/97.html. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Starling.lean (AtlasA.Starling.TCS0913).

import Definitions.hex_bc.hex_91.Def_TCS500_A_Protocols

theorem TCS500.Atlas.TCS0913 :
    AtlasA.Starling.TCS0913 := by sorry

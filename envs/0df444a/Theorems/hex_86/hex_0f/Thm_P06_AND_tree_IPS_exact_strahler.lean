-- Prove2me | Theorems.hex_86.hex_0f.Thm_P06_AND_tree_IPS_exact_strahler
-- name    : P06_AND_tree_IPS_exact_strahler
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-05T23:11:11.121077+00:00
-- url     : https://prove2.me/theorems/860f0dac-8338-56bb-a90f-4430f828784e
-- title:
--   Exact IPS source degree of a binary AND tree equals its Strahler number
-- statement:
--   Let $K$ be any field and $T$ a finite rooted full binary tree. Give every node $v$ an indeterminate $x_v$. For an internal node $v$ with left and right children $\ell,r$, use the three AND constraints
--
--   $$
--   x_\ell x_r(1-x_v),\qquad x_v(1-x_\ell),\qquad x_v(1-x_r).
--   $$
--
--   Add the leaf units $1-x_\ell$, the root unit $x_{\mathrm{root}}$, and the Boolean axioms $x_v^2-x_v$ at all nodes. Write the resulting constraints as $g_1,g_2,\ldots$. An IPS source is a polynomial $C(\mathbf{x},\mathbf{y})$ satisfying the formal identities $C(\mathbf{x},\mathbf{0})=0$ and $C(\mathbf{x},\mathbf{g}(\mathbf{x}))=1$. Its degree is the total degree jointly in the original variables and the distinct constraint placeholders, **before substitution**; no linearity in the placeholders is assumed.
--
--   Define the Strahler number by $s(\mathrm{leaf})=1$; at an internal node with child numbers $a,b$, set $s=\max(a,b)$ if $a\ne b$ and $s=a+1$ otherwise. Then
--
--   $$
--   \min_{C\text{ an IPS source for }T}\deg_{\mathbf{x},\mathbf{y}} C=s(T).
--   $$
--
--   The result gives an exact structural degree classification for this fixed tree encoding; it makes no assertion about shared-subexpression DAGs, other encodings, or general VP-IPS.
--
--   **Formalization note.** Variables and placeholders are indexed by all finite binary addresses; generators at invalid addresses are zero, and each polynomial uses finitely many indeterminates. Thus the lower bound also permits arbitrary extra unconstrained input indeterminates.
-- source:
--   P06 research log, event P06:v3:20261204T124945Z:01, dated 2026-12-04; original record is in the project private archive.

import Definitions.hex_c7.hex_c5.Def_P06AndTreeStrahler

theorem P06_AND_tree_IPS_exact_strahler {K : Type} [Field K] (t : AndTreeIPS.Tree) : AndTreeIPS.exactStrahlerDegree (R := K) t := by sorry

-- Prove2me | Theorems.hex_6e.hex_76.Thm_TCS500_Atlas_TCS0694
-- name    : TCS500.Atlas.TCS0694
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:05.181524+00:00
-- url     : https://prove2.me/theorems/6e768ec3-ba73-5de0-abd8-e3fa5e34916c
-- title:
--   Statistical-query complexity of sparse halfspaces (TCS-0694)
-- statement:
--   Let $H_{n,r}$ be the class of Boolean halfspaces on $\{0,1\}^n$ that depend on at most $r$ coordinates. Do there exist absolute constants $C\ge 2$ and $a,b>0$ such that, for all integers $n\ge 2$ and $1\le r\le n$,
--
--
--   $$
--
--   \operatorname{SQ-DIM}\!\left(H_{n,r},\,\frac{1}{C(r\log_2 n)^a}\right)\le Cn^b\;?
--
--   $$
--
--
--   The dimension is the largest number of pairwise nearly uncorrelated halfspaces under a single distribution on the cube, maximized over distributions.
--
--   A member $h\in H_{n,r}$ takes value $+1$ if $\sum_{j=1}^n w_j x_j\ge\theta$ and $-1$ otherwise, where $w\in\mathbb R^n$ has at most $r$ nonzero coordinates and $\theta\in\mathbb R$. A function counts once, regardless of its weight representations.
--
--   For a distribution $D$ on $\{0,1\}^n$ and $0<\gamma<1$, let $\operatorname{SQ-DIM}(H_{n,r},D,\gamma)$ be the largest $d$ for which there are distinct functions $h_1,\ldots,h_d\in H_{n,r}$ with
--
--
--   $$
--
--   \left|\mathbb E_{x\sim D}[h_i(x)h_j(x)]\right|\le\gamma\qquad(1\le i<j\le d).
--
--   $$
--
--
--   Then $\operatorname{SQ-DIM}(H_{n,r},\gamma)$ is the maximum over all $D$. The same $D$ is used for every pair in the family. The constants $C,a,b$ must work for every $n,r$.
--
--   Give a Lean-checked proof of the displayed bound or its negation. A negative answer must show that for every $C\ge 2$ and $a,b>0$, some $n,r,D$ admit a family of more than $Cn^b$ halfspaces with pairwise absolute correlations at most $1/[C(r\log_2n)^a]$.
-- source:
--   TCS-0694, Statistical-query complexity of sparse halfspaces, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-0694. Vitaly Feldman Open Problem: The Statistical Query Complexity of Learning Sparse Halfspaces, COLT 2014, PMLR 35, pp. 1283–1289. Full abstract, Background, attribute-efficient SQ model, Definition 1, Theorem 2 and Problem 3 read. The formal question is over the Boolean cube despite the abstract’s broader R^n motivation. Query tolerance depends polynomially on r log n, whereas the dimension bound is polynomial in n. The decision-list suggestion is omitted. https://proceedings.mlr.press/v35/feldman14c.html. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Learning.lean (Atlas500.B.tcs0694).

import Definitions.hex_45.hex_56.Def_TCS500_B_Learning

theorem TCS500.Atlas.TCS0694 :
    Atlas500.B.tcs0694 := by sorry

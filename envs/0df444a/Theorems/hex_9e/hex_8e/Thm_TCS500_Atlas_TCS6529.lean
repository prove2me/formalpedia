-- Prove2me | Theorems.hex_9e.hex_8e.Thm_TCS500_Atlas_TCS6529
-- name    : TCS500.Atlas.TCS6529
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:21.054488+00:00
-- url     : https://prove2.me/theorems/9e8e4004-fbd2-53f0-b23e-ed189e7c3728
-- title:
--   Logarithmic \(\ell_1\) distortion lower bound for planar Earth Mover Distance (TCS-6529)
-- statement:
--   Do there exist universal constants $c>0$ and $n_0\ge2$ such that
--
--   $$
--   D(n)\ge c\log_2 n\qquad\text{for every integer }n\ge n_0?
--   $$
--
--    Here $D(n)$, defined below, is the least bi-Lipschitz distortion into $\ell_1$ of the space of all probability measures on $\{0,1,\ldots,n-1\}^2$, equipped with Earth Mover Distance using Euclidean ground distances.
--
--   For $n\geq2$, a probability measure is a vector $\mu:X_n\to[0,1]$ with $\sum_x\mu(x)=1$; all real weights are allowed. For two such vectors put
--
--   $$
--   W_n(\mu,\nu)=\min_\pi\sum_{x,y\in X_n}\|x-y\|_2\pi(x,y),
--   $$
--
--    where $\pi(x,y)\geq0$, $\sum_y\pi(x,y)=\mu(x)$ for each $x$, and $\sum_x\pi(x,y)=\nu(y)$ for each $y$. The minimum exists because the set of transport plans is a nonempty compact polytope. Thus unit total mass is transported, with cost equal to distance rather than squared distance. The space $\ell_1$ consists of real sequences $z=(z_i)_{i\geq1}$ with $\sum_i|z_i|<\infty$, and norm $\|z\|_1=\sum_i|z_i|$. Define $D(n)$ to be the infimum of all $D\geq1$ for which a single map $F$ from the whole probability simplex on $X_n$ into $\ell_1$ satisfies $W_n(\mu,\nu)\leq\|F(\mu)-F(\nu)\|_1\leq D W_n(\mu,\nu)$ for every pair $\mu,\nu$. Allow arbitrary nonlinear maps; the lower inequality normalizes scale and ensures injectivity. No restriction to distributions of bounded support size, uniform weights or a fixed denominator is imposed. No linearity, sketch length, algorithmic runtime or finite output dimension is required. Finite-dimensional $\ell_1$ maps remain admissible by padding with zeros. The infimum need not be attained; matching constant-factor bounds do not require an optimum-achieving map. If no finite-distortion map exists, the infimum is infinity, although the cited upper bound rules this out for each finite grid.
--
--   Give a Lean proof that $D(n)\ge c\log_2 n$ at every sufficiently large grid size for one $c>0$. The matching logarithmic lower bound is recorded below among the dated results.
-- source:
--   TCS-6529, Logarithmic \(\ell_1\) distortion lower bound for planar Earth Mover Distance, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6529. Assaf Naor; Gideon Schechtman Planar Earthmover Is Not in \(L_1\), Introduction and Theorem 1.1; Section 3, Lemma 3.1, finite-dimensional ℓ1 reduction; saved author PDF planar-earthmover.pdf. https://doi.org/10.1137/05064206X. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Geometry.lean (Atlas500.B.tcs6529).

import Definitions.hex_11.hex_60.Def_TCS500_B_Geometry

theorem TCS500.Atlas.TCS6529 :
    Atlas500.B.tcs6529 := by sorry

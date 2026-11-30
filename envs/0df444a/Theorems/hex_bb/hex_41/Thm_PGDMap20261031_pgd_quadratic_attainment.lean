-- Prove2me | Theorems.hex_bb.hex_41.Thm_PGDMap20261031_pgd_quadratic_attainment
-- name    : PGDMap20261031.pgd_quadratic_attainment
-- status  : Proved
-- author  : @Somehow
-- created : 2026-10-31T13:04:03.161547+00:00
-- url     : https://prove2.me/theorems/bb418474-8a5c-4ecc-9cee-6483dd56c591
-- title:
--   Lemma 2: quadratic-penalty matching instances
-- statement:
--   ## Statement
--
--   Here $E=\mathbb R^1$ with its Euclidean norm, and the fixed penalty has domain $D=E$ and total value $\rho(z)=(\mu/2)\|z\|^2$. For a real $L$, a pair of total functions $f:E\to\mathbb R$ and $g:E\to E$ is $L$-smooth convex here when $f$ is convex on all of $E$, $f$ has gradient $g(z)$ at every $z\in E$, and $\|g(a)-g(b)\|\le L\|a-b\|$ for every $a,b\in E$. For real $\gamma$, natural $n$, and a sequence $x:\mathbb N\to E$, the trajectory condition through $n$ means that $x_i\in D$ for every natural $i\le n$, and that, for every natural $i<n$ and every $y\in D$, $\rho(x_{i+1})+\|x_{i+1}-(x_i-\gamma g(x_i))\|^2/(2\gamma)\le\rho(y)+\|y-(x_i-\gamma g(x_i))\|^2/(2\gamma)$. No condition is imposed on indices above $n$. Set $\Delta_n=f(x_0)+\rho(x_0)-f(x_n)-\rho(x_n)$ and $R_n(\gamma)=\|x_{n-1}-x_n\|^2/\gamma^2$, where $n-1$ is truncated to $0$ at $n=0$ and real division by zero is $0$. For $N\in\mathbb N$ (including $0$) and $h,q\in\mathbb R$, put $b=1+hq$, define $A_N(h,q)=2/[h(2N-h)]$ if $q=0$ and $A_N(h,q)=2q/[b^{2N}-1-h^2q]$ otherwise, define $B_N(h,q)=2(1+q)(1-h)^{\,2N-2}/[b^{2N}-(1-h)^{2N}]$, and define $C_N(h,q)=2/[h(2-h+hq)]$ when $N=1$ and $C_N(h,q)=\max\{A_N(h,q),B_N(h,q)\}$ otherwise. The exponent $2N-2$ in $B_N$ uses subtraction in $\mathbb N$, so it is $0$ when $N=0$ or $N=1$. Every division is division in $\mathbb R$, with division by zero equal to zero. For every real $L,\mu,h$ and natural $N$ with $L>0$, $\mu\ge0$, $0<h<2$, and $N\ge1$, take $E=\mathbb R^1$, $D=E$, and $\rho(z)=(\mu/2)\|z\|^2$. There exist total $f:E\to\mathbb R$, $g:E\to E$, and $x:\mathbb N\to E$ for which $f,g$ are $L$-smooth convex, the trajectory condition holds through $N$ with $\gamma=h/L$, $\Delta_N>0$, and $C_N(h,\mu/L)=R_N(h/L)/(L\Delta_N)$; no quadratic form for $f$ is required.
-- source:
--   Exact Residual Curves for Proximal Gradient Descent with a Fixed Penalty, manuscript dated 2026-10-30, Lemma 2, p. 6; local source: 01_PGD_Exact_Residual_Curve.pdf

import Definitions.hex_f8.hex_88.Def_PGDMap20261031_PGD
open PGDMap20261031

theorem PGDMap20261031.pgd_quadratic_attainment : QuadraticAttainmentClaim := by sorry

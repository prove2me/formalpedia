-- Prove2me | Theorems.hex_7b.hex_9c.Thm_TCS500_Atlas_TCS6622
-- name    : TCS500.Atlas.TCS6622
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:49:47.242853+00:00
-- url     : https://prove2.me/theorems/7b9c0a25-491b-5ee8-a1a4-dfdc8c98aa9a
-- title:
--   Kannan–Tetali–Vempala conjecture (TCS-6622)
-- statement:
--   Do universal constants $K,c>0$ exist such that, for all $r,s\ge 1$ and all nonnegative integer margins $a\in \mathbb{N} ^{r},b\in \mathbb{N} ^{s}$ with a nonempty realization set $\Omega (a,b)$, the lazy switch chain below satisfies $t_{\mathrm{mix}}(1/4)\le K(r+s)^{c}$?
--
--   For integers $r,s\ge1$, let $a\in\mathbb Z_{\ge0}^{r}$ and $b\in\mathbb Z_{\ge0}^{s}$. The promised nonempty set $\Omega(a,b)$ consists of binary matrices $M\in\{0,1\}^{r\times s}$ with row sums $a_i$ and column sums $b_j$. At each attempted transition independently, stay with probability $1/2$. Otherwise choose an unordered pair of distinct rows uniformly and an unordered pair of distinct columns uniformly and independently. If their rectangle has either alternating pattern $\left(\begin{smallmatrix}1&0\\0&1\end{smallmatrix}\right)$ or $\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$, replace it by the other; otherwise stay. If $r<2$ or $s<2$, the state space is a singleton and the chain stays. Let $P$ be the transition matrix and $\pi$ the uniform distribution on $\Omega(a,b)$. For an integer $t\ge0$, define $d(t)=\max_{M\in\Omega(a,b)}\frac12\sum_{N\in\Omega(a,b)}|P^t(M,N)-1/|\Omega(a,b)||$. Let $t_{\rm mix}(1/4)=\min\{t\in\mathbb Z_{\ge0}:d(t)\le1/4\}$, or $+\infty$ if this set is empty. Time counts attempted transitions, including holds. The polynomial bound must use the same constants for every dimension and feasible pair of margins, without density, regularity or balance assumptions. This is a mathematical mixing-time question, with no requirement on bit complexity or implementation of a sampler.
--
--   Give a complete Lean-checked proof that universal constants $K,c>0$ bound the specified worst-case mixing time by $K(r+s)^c$ for every nonempty binary-margin state space, or prove its logical negation in Lean: for every such pair of constants there are feasible dimensions and margins violating that bound. The theorem must concern the exact lazy chain and every starting matrix defined here.
-- source:
--   TCS-6622, Kannan–Tetali–Vempala conjecture, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6622. Corrie Jacobien Carstens; Pieter Kleer Speeding up Switch Markov Chains for Sampling Bipartite Graphs with Given Degree Sequence, APPROX/RANDOM 2018, article 36; comparison with Curveball and the original switch-chain conjecture https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.APPROX-RANDOM.2018.36. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Chains.lean (Atlas500.GroupC.TCS6622).

import Definitions.hex_36.hex_f5.Def_TCS500_C_Circuits

theorem TCS500.Atlas.TCS6622 :
    Atlas500.GroupC.TCS6622 := by sorry

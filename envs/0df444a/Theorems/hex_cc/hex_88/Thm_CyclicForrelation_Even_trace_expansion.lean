-- Prove2me | Theorems.hex_cc.hex_88.Thm_CyclicForrelation_Even_trace_expansion
-- name    : CyclicForrelation.Even.trace_expansion
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:14:56.825058+00:00
-- url     : https://prove2.me/theorems/cc888e68-9224-5dd7-b45c-b8bd0ea5893d
-- title:
--   Eq. (2): trace expansion of $T_k$ over the closed cycle
-- statement:
--   For $k\ge1$ and arbitrary sign functions $f_0,\dots,f_{k-1}:\mathbb F_2^n\to\{\pm1\}$,
--   $$T_k(f)=\frac1N\operatorname{Tr}(D_{f_0}U\cdots D_{f_{k-1}}U)=N^{-k/2-1}\sum_{x_0,\dots,x_{k-1}\in\mathbb F_2^n}\ \prod_{j=0}^{k-1}f_j(x_j)\,(-1)^{\sum_{j=0}^{k-1}x_j\cdot x_{j+1}},$$
--   with $x_k=x_0$, where $U(x,y)=N^{-1/2}(-1)^{x\cdot y}$.
--
--   This is the finite-sum form of the cyclic trace on which the sampling estimator (28) is built: $T_k=N^{k/2-1}\,\mathbb E[h(X_0,\dots,X_{k-1})]$ for independent uniform $X_j$.
-- source:
--   Yuxin Zhang and Changpeng Shao, Exponential quantum-classical query separations for cyclic Forrelation, STOC 2027 submission #333, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/333.pdf, p. 3, Eq. (2).

import Definitions.hex_65.hex_d1.Def_CyclicForrelation_Even_cyclicTrace

namespace CyclicForrelation.Even

/-- Eq. (2): for k ≥ 1 the normalized cyclic trace equals the closed-cycle finite sum
N^(-k/2-1) Σ_x Π_j f_j(x_j) (-1)^(Σ_j x_j · x_{j+1}), x_k = x_0. -/
theorem trace_expansion (n k : ℕ) (hk : 1 ≤ k) (f : OracleTuple n k) :
    cyclicTrace f = cyclicSum f := by sorry

end CyclicForrelation.Even

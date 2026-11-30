-- Prove2me | Theorems.hex_99.hex_d9.Thm_RGGThreshold_rbt_f2
-- name    : RGGThreshold.rbt_f2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:19:21.582116+00:00
-- url     : https://prove2.me/theorems/99d9c723-67c8-5dc2-a855-228f4b0b7fae
-- title:
--   Half-variance of $X$ minus the mean of $Y'$ (Lemma 8.7, spectral-free)
-- statement:
--   For every $K,C_1>0$ and $B_1$ there are $C>0$ and $B,N$ such that for $n\ge N$, parameters in $\mathrm{RbtRange}(C,B)$ and data satisfying $\mathrm{RbtHyp}$,
--   $$\Big(2\sum_i\sigma_i^2\Big(\sum_jM_{ij}m_j\Big)^2+\sum_{i,j}M_{ij}^2\sigma_i^2\sigma_j^2\Big)-\sum_{i,j}\kappa_{ij}e_ie_j\le\frac{T_3}{d}+CL^BR_{n,d,p},$$
--   where $\sigma_i^2=e_i-m_i^2$, $T_3=\sum_{v<r}\sum_{v<i<j}\lambda_{vi}\lambda_{vj}\lambda_{ri}\lambda_{rj}\big(1+\lambda_{vr}(z_p-\lambda_{vr})\big)$ and $R_{n,d,p}$ is the error term of Proposition 2.1.
--
--   The first bracket is $\tfrac12\operatorname{Var}(X)$ and the subtracted sum is $\mathbb E Y'$; the nonpositive term $-\sum\lambda_{vi}^2\lambda_{vj}^2\lambda_{ij}^2/(2d)$ of Lemma 8.7 is dropped.
--
--   **Setting.** Here $L=\log n$, $\lambda_{ij}$ are the weights of $H$ ($\lambda_{ij}=a/p$ on edges, $-a/(1-p)$ on non-edges, $a=\phi(z_p)$), $\iota_{ij}=\langle \pi_v(w_i),\pi_v(w_j)\rangle$ are the inner products of the first $v$ coordinates of the rows of $W$, and
--   $$M_{ij}=\tfrac{\sqrt d}{2}\big(\lambda_{vij}+q_{vij}\big),\qquad \kappa_{ij}=\tfrac d2\,\lambda(\alpha_{vij})\big(\lambda(\alpha_{vij})+\alpha_{vij}\big)\qquad(v<i<j),$$
--   symmetrised for $M$ and zero otherwise, as in Section 8 with $\lambda_{vij}=\pm\lambda(\alpha_{vij})$ and $q_{vij}$ the correction of Claim 7.3. The hypothesis $\mathrm{RbtHyp}$ states that $H\in\mathcal E_w$ (constant $K$), $v+1<n$, the projection event $\Pi_v$ holds, and $m,e,f$ approximate the first, second and fourth moments of the revealed coordinates as in Proposition 6.1 (errors $C_1L^{B_1}(\log d)^{B_1}n/d^{3/2}$, $C_1L^{B_1}(\log d)^{B_1}\sqrt n/d^{3/2}$ and $0\le f_i\le C_1L^{B_1}/d^2$). $\mathrm{RbtRange}(C,B)$ is the range $n^{-1/5}L^B\le p\le 1/3$, $d\ge Cn^2pL^B$, $d\ge n^{12/5}$, $d\ge n^3p^3$.
-- source:
--   Hunter–Milojević–Sudakov, Distinguishability Threshold for Random Geometric Graphs, arXiv:2607.22480 (held version), Lemma 8.7, pp.31–32 (with $Y'=\sum\kappa_{ij}u_i^2u_j^2$ in place of $Y$)

import Mathlib
import Definitions.hex_9d.hex_6b.Def_RGGThreshold_rbtf

open MeasureTheory

namespace RGGThreshold

theorem rbt_f2 : ∀ K : ℝ, 0 < K → ∀ C₁ : ℝ, 0 < C₁ → ∀ B₁ : ℕ,
    ∃ (C : ℝ) (B N : ℕ), 0 < C ∧
    ∀ n : ℕ, N ≤ n → ∀ (p : ℝ) (d : ℕ), RbtRange C B n p d →
    ∀ (H : SimpleGraph (Fin n)) (v : Fin n) (W : Fin n → Fin n → ℝ) (m e f : Fin n → ℝ),
    RbtHyp K C₁ B₁ p d H v W m e f →
    qfHalfVar (rbtM p d H v W) m e - qfMeanY (rbtKap p d H v W) e ≤
      rbtT3 p H v / d + C * Real.log n ^ B * Rerr n d p := by sorry

end RGGThreshold

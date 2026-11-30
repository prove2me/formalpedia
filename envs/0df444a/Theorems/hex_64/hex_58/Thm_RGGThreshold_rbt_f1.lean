-- Prove2me | Theorems.hex_64.hex_58.Thm_RGGThreshold_rbt_f1
-- name    : RGGThreshold.rbt_f1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:19:20.986221+00:00
-- url     : https://prove2.me/theorems/64581e69-c806-5b3e-b2be-59006230c599
-- title:
--   Expectation of $X$ in the final calculation (Lemma 8.6)
-- statement:
--   For every $K,C_1>0$ and $B_1$ there are $C>0$ and $B,N$ such that for $n\ge N$, parameters in $\mathrm{RbtRange}(C,B)$ and data satisfying $\mathrm{RbtHyp}$,
--   $$\sum_{i,j}M_{ij}m_im_j\le A_v+\frac{T_1}{\sqrt d}+\frac{T_2}{d}+C L^B R_{n,d,p},$$
--   where $A_v$ is the boundary sum of Claim 7.3, $T_1=\sum_{v<i<j}\lambda_{vi}\lambda_{vj}\lambda_{ij}$, $T_2=\sum_{v<r}\sum_{v<i<j}\lambda_{vi}\lambda_{vj}\lambda_{ri}\lambda_{rj}\lambda_{ij}(z_p-\lambda_{ij})$ and $R_{n,d,p}=n^{3/2}p^{1/2}/d+(n^3p^2+n^{5/2})/d^{3/2}+n^4p^2/d^2$.
--
--   The left side is $\mathbb E X$ for independent coordinates with means $m$; this is the upper-bound half of Lemma 8.6.
--
--   **Setting.** Here $L=\log n$, $\lambda_{ij}$ are the weights of $H$ ($\lambda_{ij}=a/p$ on edges, $-a/(1-p)$ on non-edges, $a=\phi(z_p)$), $\iota_{ij}=\langle \pi_v(w_i),\pi_v(w_j)\rangle$ are the inner products of the first $v$ coordinates of the rows of $W$, and
--   $$M_{ij}=\tfrac{\sqrt d}{2}\big(\lambda_{vij}+q_{vij}\big),\qquad \kappa_{ij}=\tfrac d2\,\lambda(\alpha_{vij})\big(\lambda(\alpha_{vij})+\alpha_{vij}\big)\qquad(v<i<j),$$
--   symmetrised for $M$ and zero otherwise, as in Section 8 with $\lambda_{vij}=\pm\lambda(\alpha_{vij})$ and $q_{vij}$ the correction of Claim 7.3. The hypothesis $\mathrm{RbtHyp}$ states that $H\in\mathcal E_w$ (constant $K$), $v+1<n$, the projection event $\Pi_v$ holds, and $m,e,f$ approximate the first, second and fourth moments of the revealed coordinates as in Proposition 6.1 (errors $C_1L^{B_1}(\log d)^{B_1}n/d^{3/2}$, $C_1L^{B_1}(\log d)^{B_1}\sqrt n/d^{3/2}$ and $0\le f_i\le C_1L^{B_1}/d^2$). $\mathrm{RbtRange}(C,B)$ is the range $n^{-1/5}L^B\le p\le 1/3$, $d\ge Cn^2pL^B$, $d\ge n^{12/5}$, $d\ge n^3p^3$.
-- source:
--   Hunter–Milojević–Sudakov, Distinguishability Threshold for Random Geometric Graphs, arXiv:2607.22480 (held version), Lemma 8.6, eq. (16), pp.30–31

import Mathlib
import Definitions.hex_9d.hex_6b.Def_RGGThreshold_rbtf

open MeasureTheory

namespace RGGThreshold

theorem rbt_f1 : ∀ K : ℝ, 0 < K → ∀ C₁ : ℝ, 0 < C₁ → ∀ B₁ : ℕ,
    ∃ (C : ℝ) (B N : ℕ), 0 < C ∧
    ∀ n : ℕ, N ≤ n → ∀ (p : ℝ) (d : ℕ), RbtRange C B n p d →
    ∀ (H : SimpleGraph (Fin n)) (v : Fin n) (W : Fin n → Fin n → ℝ) (m e f : Fin n → ℝ),
    RbtHyp K C₁ B₁ p d H v W m e f →
    qfMean (rbtM p d H v W) m ≤
      Avert p H v W + rbtT1 p H v / Real.sqrt d + rbtT2 p H v / d +
        C * Real.log n ^ B * Rerr n d p := by sorry

end RGGThreshold

-- Prove2me | Theorems.hex_87.hex_ed.Thm_RGGThreshold_rb_74
-- name    : RGGThreshold.rb_74
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:52:17.856131+00:00
-- url     : https://prove2.me/theorems/87ed7bd3-4b79-5136-99bf-9c713869a4f4
-- title:
--   MGF bound under Setup ($\star$) (Lemma 7.4, spectral-free form)
-- statement:
--   For every $K>0$ there are $C>0$ and $B\in\mathbb N$ such that the following holds for all large $n$, all $p$ with $n^{-1/5}(\log n)^B\le p\le1/3$, all $d\ge\max(Cn^2p(\log n)^B,n^{12/5},n^3p^3)$, all $\tau$ with $\Pr[t\ge\tau]=p$ for $t\sim\sigma_d$ (so $\tau=c_{p,d}/\sqrt d$), every $H\in\mathcal E_w(K)$, every vertex $v$ with $v+1<n$, and every array $t$ whose first $v$ columns satisfy the projection event $\Pi_v$ (Definition 2.4, with threshold $10\sqrt{n\log n}/d$ in place of $10\sqrt{n\log d}/d$; 0-based columns, $W=W(t)$ the coordinate matrix).
--
--   Under Setup ($\star$) let $u_i=x_i\mathbf 1\{|x_i|\le10\sqrt{\log d/d}\}$ be the truncated revealed coordinates $x_i=t_{iv}r_i(v)$, $\beta_{ij}=\sqrt d\,u_iu_j$, $\alpha_{sij}=\mp z_p\pm\sqrt d\langle\pi_v(w_i),\pi_v(w_j)\rangle$ (upper signs on edges), $\lambda_{sij}=\pm\lambda(\alpha_{sij})$ with $\lambda=\phi/\Phi$, $q_{sij}=\lambda_{ij}(z_p-\lambda_{ij})\sum_{r>v}\lambda_{ir}\lambda_{jr}/\sqrt d$, and
--
--   $$S'=\sum_{v<i<j}(\lambda_{sij}+q_{sij})\beta_{ij}-\sum_{v<i<j}\lambda(\alpha_{sij})\big(\lambda(\alpha_{sij})+\alpha_{sij}\big)\frac{\beta_{ij}^2}2 .$$
--
--   Then
--
--   $$\mathbb E_\star e^{S'}\le\exp\Big(A_v+\frac1{\sqrt d}\sum_{v<i<j}\lambda_{vi}\lambda_{vj}\lambda_{ij}+\frac1d\sum_{v<r}\sum_{v<i<j}\lambda_{vi}\lambda_{vj}\lambda_{ri}\lambda_{rj}\big(1+\lambda_{ij}(z_p-\lambda_{ij})+\lambda_{vr}(z_p-\lambda_{vr})\big)+C(\log n)^BR_{n,d,p}\Big),$$
--
--   where $A_v=\sum\lambda_{ij}\lambda_{ir}\lambda_{jr}(z_p-\lambda_{ij})\langle\pi_v(w_i),\pi_v(w_j)\rangle$ over $v\le i<j$, $v\le r$ with $i=v$ or $r=v$ (Claim 7.3). Compared with the paper, the second-order term uses $\lambda(\lambda+\alpha)\ge0$ instead of $\lambda^2$, which absorbs the term $\Sigma_2$ of Claim 7.1 without the spectral bound of Claim 7.2.
-- source:
--   Hunter–Milojević–Sudakov, Distinguishability Threshold for Random Geometric Graphs, arXiv:2607.22480 (STOC 2027 #822), Lemma 7.4, p.25, and Section 8 (Lemma 8.1, Proposition 8.3, Lemmas 8.4, 8.6, 8.7, Claim 8.8)

import Mathlib
import Definitions.hex_c1.hex_3a.Def_RGGThreshold_routeBn
import Definitions.hex_c1.hex_dc.Def_RGGDetect_erLaw

open MeasureTheory

namespace RGGThreshold

theorem rb_74 : ∀ K : ℝ, 0 < K → ∃ (C : ℝ) (B N : ℕ), 0 < C ∧
    ∀ n : ℕ, N ≤ n → ∀ p : ℝ, (n : ℝ) ^ (-(1 / 5 : ℝ)) * Real.log n ^ B ≤ p → p ≤ 1 / 3 →
    ∀ d : ℕ, C * (n : ℝ) ^ 2 * p * Real.log n ^ B ≤ d → (n : ℝ) ^ (12 / 5 : ℝ) ≤ d →
    (n : ℝ) ^ 3 * p ^ 3 ≤ d →
    ∀ τ : ℝ, (sphMarg d).real (Set.Ici τ) = p →
    ∀ H : SimpleGraph (Fin n), InEw K n p H →
    ∀ v : Fin n, v.val + 1 < n → ∀ t : Fin n → Fin n → ℝ, projWn d v.val (tW t) →
    ∫ u, Real.exp (Sstar p d H v (tW t) (xtr d t v u)) ∂(starLaw n d τ H v t) ≤
    Real.exp (Avert p H v (tW t) + lsumStep p d H v + C * Real.log n ^ B * Rerr n d p) := by sorry

end RGGThreshold

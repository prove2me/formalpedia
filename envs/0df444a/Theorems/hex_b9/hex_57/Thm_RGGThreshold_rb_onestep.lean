-- Prove2me | Theorems.hex_b9.hex_57.Thm_RGGThreshold_rb_onestep
-- name    : RGGThreshold.rb_onestep
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:51:42.463965+00:00
-- url     : https://prove2.me/theorems/b9576fb5-b22f-5a2f-a3c0-6fdceb8da87a
-- title:
--   One-step bound of the induction (Lemma 5.1, step $s\to s-1$)
-- statement:
--   For every $K>0$ there are $C>0$ and $B\in\mathbb N$ such that the following holds for all large $n$, all $p$ with $n^{-1/5}(\log n)^B\le p\le1/3$, all $d\ge\max(Cn^2p(\log n)^B,n^{12/5},n^3p^3)$, all $\tau$ with $\Pr[t\ge\tau]=p$ for $t\sim\sigma_d$ (so $\tau=c_{p,d}/\sqrt d$), every $H\in\mathcal E_w(K)$, every vertex $v$ with $v+1<n$, and every array $t$ whose first $v$ columns satisfy the projection event $\Pi_v$ (Definition 2.4, with threshold $10\sqrt{n\log n}/d$ in place of $10\sqrt{n\log d}/d$; 0-based columns, $W=W(t)$ the coordinate matrix).
--
--   Let column $v$ of $t$ be resampled, $u_i\sim\sigma_{d-v}$ independently for $i>v$, and write $W'=W(t[v\leftarrow u])$. Then
--
--   $$\mathbb E_u\Big[\mathbf 1\{G\text{ agrees with }H\text{ on the edges }vi,\ i>v\}\,\mathbf 1_{T_{v+1}\wedge\Pi_{v+1}}(W')\prod_{v<i<j}\Phi_{v+1,ij}(W')\,e^{Z_{v+1}(W')}\Big]\le\prod_{v\le i<j}\Phi_{v,ij}(W)\,\exp\big(Z_v(W)+f(H_v)-f(H_{v+1})+C(\log n)^BR_{n,d,p}\big),$$
--
--   where $\Phi_{sij}$, $Z_s$ are as in Lemma 5.1 and $f(H_s)=\kappa_\triangle N_\triangle(H_s)/\sqrt d+\kappa_\square N_\square(H_s)/d+\kappa_\diamond N_\diamond(H_s)/d$ for the subgraph $H_s$ induced on $\{s,\dots,n-1\}$.
-- source:
--   Hunter–Milojević–Sudakov, Distinguishability Threshold for Random Geometric Graphs, arXiv:2607.22480 (STOC 2027 #822), proof of Lemma 5.1, eq. (10), pp.18–19

import Mathlib
import Definitions.hex_c1.hex_3a.Def_RGGThreshold_routeBn
import Definitions.hex_c1.hex_dc.Def_RGGDetect_erLaw

open MeasureTheory

namespace RGGThreshold

open Classical in
theorem rb_onestep : ∀ K : ℝ, 0 < K → ∃ (C : ℝ) (B N : ℕ), 0 < C ∧
    ∀ n : ℕ, N ≤ n → ∀ p : ℝ, (n : ℝ) ^ (-(1 / 5 : ℝ)) * Real.log n ^ B ≤ p → p ≤ 1 / 3 →
    ∀ d : ℕ, C * (n : ℝ) ^ 2 * p * Real.log n ^ B ≤ d → (n : ℝ) ^ (12 / 5 : ℝ) ≤ d →
    (n : ℝ) ^ 3 * p ^ 3 ≤ d →
    ∀ τ : ℝ, (sphMarg d).real (Set.Ici τ) = p →
    ∀ H : SimpleGraph (Fin n), InEw K n p H →
    ∀ v : Fin n, v.val + 1 < n → ∀ t : Fin n → Fin n → ℝ, projWn d v.val (tW t) →
    ∫ u, (if (∀ i : Fin n, v < i → ((tGraph τ (colUpd t v u)).Adj v i ↔ H.Adj v i)) ∧
        truncW d (v.val + 1) (tW (colUpd t v u)) ∧ projWn d (v.val + 1) (tW (colUpd t v u))
      then prodPhi p d H (v.val + 1) (tW (colUpd t v u)) *
        Real.exp (Zs p H (v.val + 1) (tW (colUpd t v u)))
      else 0) ∂(colLaw n d v) ≤
    prodPhi p d H v.val (tW t) * Real.exp (Zs p H v.val (tW t) +
      (fHs d p H v.val - fHs d p H (v.val + 1)) + C * Real.log n ^ B * Rerr n d p) := by sorry

end RGGThreshold

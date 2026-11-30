-- Prove2me | Theorems.hex_b2.hex_15.Thm_ExactKMeans_ProductReduction_selector_gap_inequality
-- name    : ExactKMeans.ProductReduction.selector_gap_inequality
-- status  : Proved
-- author  : @milia
-- created : 2026-11-28T23:29:03.582498+00:00
-- url     : https://prove2.me/theorems/b215a695-2b31-50e4-aaa5-9ef1457a2e60
-- title:
--   Coordinate gap inequality for selector two-clusterings (Lemma 15, analytic core)
-- statement:
--   This is the analytic core of the optimal-partition analysis of one selector (Lemma 15 of Section 5). It is stated in coordinates, so that it involves only real numbers.
--
--   Use the Section 5 normalization: $a,b\ge1$, $ab\ge2$, odd $t\ge3$, $N=abt$, $\lambda=N^{12}-t+1$, $M=bN^{12}$, and the angle $\alpha$ and radius $r=1/(\sqrt b\,N^{12}\sin\alpha)$ of the construction. Put
--
--   $$
--   \theta_l=2\Big(l+1-\tfrac t2\Big)\alpha,\qquad \varphi_s=2\Big(s-\tfrac{t-1}2\Big)\alpha .
--   $$
--
--   A cluster of the selector is described by its profile: the numbers $h_+,h_-\le b\lambda$ of positive and negative heavy points it contains, and, for each plane $j<b$, $0/1$ patterns $P_j,R_j$ on the $t-1$ positive and negative arc points of that plane. Write $\delta_{jl}=P_{jl}-R_{jl}$ and
--
--   $$
--   x_j=\frac{h_+-h_-}{b}-\sum_{l<t-1}\delta_{jl}\sin\theta_l,\qquad
--   y_j=\sum_{l<t-1}\delta_{jl}\cos\theta_l,\qquad
--   m=h_++h_-+\sum_{j<b}\sum_{l<t-1}(P_{jl}+R_{jl}).
--   $$
--
--   Then $\sum_j(x_je_j+y_je_j^\perp)$ is the sum of the points of the cluster and $m$ is its size. Assume:
--
--   * **(arc identities)** for every integer $0\le s\le t-1$, with $\sigma_l(s)=+1$ for $l<s$ and $-1$ otherwise,
--   $$
--   \lambda-\sum_{l<t-1}\sigma_l(s)\sin\theta_l=\frac{\cos\varphi_s}{\sin\alpha},\qquad
--   \sum_{l<t-1}\sigma_l(s)\cos\theta_l=\frac{\sin\varphi_s}{\sin\alpha};
--   $$
--   * **(few misplaced heavy points)** $4\,(b\lambda-h_++h_-)\le b\lambda$;
--   * **(not a prefix profile)** it is not the case that $h_+=b\lambda$, $h_-=0$ and every plane carries the prefix pattern of $s_j=\#\{l: P_{jl}=1\}$, that is, $P_{jl}=1\iff l<s_j$ and $R_{jl}=1\iff s_j\le l$.
--
--   **Claim.**
--   $$
--   \sum_{j<b}\big(x_j^2+y_j^2\big)\;\le\; r^2\,m\,(2M-m)\;-\;\frac{1}{2N^{12}} .
--   $$
--
--   The prefix sets of Lemma 14 satisfy this with equality and without the last term. The inequality is the quantitative core of the gap in Lemma 15: for a symmetric configuration of $2M$ points, the two-cluster cost equals $B_1-\|S\|^2\big(\tfrac1m+\tfrac1{2M-m}\big)$.
--
--   **Formalization Note.** Patterns are functions $\mathrm{Fin}\,b\to\mathbb N\to\mathrm{Bool}$, and sums run over $l\in\{0,\dots,t-2\}$. The arc identities are hypotheses, not consequences: they are exactly the coordinate form of Lemma 14's mean identity, and the parent proof derives them from it.
-- source:
--   Bai, Fomin, Xu (2026), Exact Euclidean k-Means: Faster in the Plane, Hard Beyond It, held STOC 2027 submission; SHA-256 89f18334320ba73627305c6f8870ae70fef423ca012f8b71a3052e407c7e62ec, Lemma 15, printed p. 32 (PDF 33): quantitative step of the optimal two-center analysis

import Definitions.hex_9c.hex_ab.Def_ExactKMeans_ProductReduction_Selector

open scoped BigOperators Classical
open Finset
open ExactKMeans.ProductReduction

namespace ExactKMeans.ProductReduction

theorem selector_gap_inequality (p : Parameters) (hp hm : ℕ) (hhp : hp ≤ p.b * p.lam)
    (hhm : hm ≤ p.b * p.lam) (P R : Fin p.b → ℕ → Bool) :
    let bz : Bool → ℤ := fun x => if x then 1 else 0
    let th : ℕ → ℝ := fun l => 2 * ((l : ℝ) + 1 - (p.t : ℝ) / 2) * p.alpha
    let ph : ℕ → ℝ := fun s => 2 * ((s : ℝ) - ((p.t : ℝ) - 1) / 2) * p.alpha
    let sgn : ℕ → ℕ → ℝ := fun s l => if l < s then 1 else -1
    let cnt : (ℕ → Bool) → ℕ := fun Q => ((range (p.t - 1)).filter (fun l => Q l = true)).card
    let x : Fin p.b → ℝ := fun j => ((hp : ℝ) - hm) / p.b -
      ∑ l ∈ range (p.t - 1), ((bz (P j l) - bz (R j l) : ℤ) : ℝ) * Real.sin (th l)
    let y : Fin p.b → ℝ := fun j =>
      ∑ l ∈ range (p.t - 1), ((bz (P j l) - bz (R j l) : ℤ) : ℝ) * Real.cos (th l)
    let m : ℝ := (hp : ℝ) + hm + ∑ j, ∑ l ∈ range (p.t - 1), ((bz (P j l) + bz (R j l) : ℤ) : ℝ)
    (∀ s ≤ p.t - 1,
      (p.lam : ℝ) - ∑ l ∈ range (p.t - 1), sgn s l * Real.sin (th l) =
          Real.cos (ph s) / Real.sin p.alpha ∧
        ∑ l ∈ range (p.t - 1), sgn s l * Real.cos (th l) = Real.sin (ph s) / Real.sin p.alpha) →
    4 * (((p.b * p.lam : ℕ) : ℝ) - hp + hm) ≤ ((p.b * p.lam : ℕ) : ℝ) →
    ¬ (hp = p.b * p.lam ∧ hm = 0 ∧ ∀ j, ∀ l < p.t - 1,
      (P j l = true ↔ l < cnt (P j)) ∧ (R j l = true ↔ cnt (P j) ≤ l)) →
    ∑ j, (x j ^ 2 + y j ^ 2) ≤
      p.r ^ 2 * m * (2 * (p.b * (p.N : ℝ) ^ 12) - m) - 1 / (2 * (p.N : ℝ) ^ 12) := by sorry

end ExactKMeans.ProductReduction

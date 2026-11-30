-- Prove2me | Theorems.hex_b3.hex_8f.Thm_RGGThreshold_rbf_cpkle
-- name    : RGGThreshold.rbf_cpkle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:08:32.238479+00:00
-- url     : https://prove2.me/theorems/b38f0b82-4a69-5820-b00d-63bb3711d2a5
-- title:
--   Sphere threshold versus Gaussian quantile for $p\le1/3$
-- statement:
--   There is an absolute constant $C$ such that the following holds. Let $k\ge3$ be an integer and $p\in(0,1/3]$. Let $Y=\sqrt k\,y(1)$ with $y$ uniform on $S^{k-1}\subset\mathbb R^k$, let $c$ be any real number with $\Pr[Y\ge c]=p$, and let $z_p=\Phi^{-1}(1-p)$ be the Gaussian quantile. Then
--
--   $$|c-z_p|\le\frac{C\,\big(1+\log(1/p)\big)^3}{k}.$$
--
--   This strengthens the second part of Lemma 4.5 of the paper ($c_{p,k}=z_p+\tilde O(1/k)$ for $p\ge1/k$): the logarithmic loss depends only on $p$, not on $k$. It is needed when $k$ (the dimension $d$) is much larger than any polynomial in $1/p$.
-- source:
--   Hunter–Milojević–Sudakov, Distinguishability Threshold for Random Geometric Graphs, arXiv:2607.22480 (STOC 2027 #822), Lemma 4.5, p.13 (second statement, with the polylogarithmic factor in $1/p$ instead of $k$)

import Mathlib
import Definitions.hex_e4.hex_a9.Def_RGGThreshold_gaussCDF
import Definitions.hex_0f.hex_b8.Def_RGGThreshold_sphCDF

namespace RGGThreshold

theorem rbf_cpkle : ∃ C : ℝ, ∀ k : ℕ, 3 ≤ k → ∀ p : ℝ, 0 < p → p ≤ 1 / 3 → ∀ c : ℝ,
    (RGGDetect.unifSphere k).real {y | c ≤ Real.sqrt k * firstCoord y} = p →
    |c - zp p| ≤ C * (1 + Real.log (1 / p)) ^ 3 / k := by sorry

end RGGThreshold

-- Prove2me | Theorems.hex_cd.hex_a4.Thm_RGGThreshold_rbf_cpk
-- name    : RGGThreshold.rbf_cpk
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:04:28.508845+00:00
-- url     : https://prove2.me/theorems/cda4b1e9-36a6-542a-9cd7-4bcba04de8a3
-- title:
--   Sphere threshold versus Gaussian quantile, $|c_{p,k}-z_p|\le C(1+\log p^{-1})^3/k$
-- statement:
--   There is an absolute constant $C$ such that the following holds. Let $k\ge3$ be an integer and $p\in(0,1/3)$. Let $Y=\sqrt k\,y(1)$ with $y$ uniform on $S^{k-1}\subset\mathbb R^k$, let $c$ be any real number with $\Pr[Y\ge c]=p$, and let $z_p=\Phi^{-1}(1-p)$ be the Gaussian quantile. Then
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

theorem rbf_cpk : ∃ C : ℝ, ∀ k : ℕ, 3 ≤ k → ∀ p : ℝ, 0 < p → p < 1 / 3 → ∀ c : ℝ,
    (RGGDetect.unifSphere k).real {y | c ≤ Real.sqrt k * firstCoord y} = p →
    |c - zp p| ≤ C * (1 + Real.log (1 / p)) ^ 3 / k := by sorry

end RGGThreshold

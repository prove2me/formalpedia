-- Prove2me | Theorems.hex_7d.hex_9f.Thm_CtxBilateralTrade_lemma_4_5
-- name    : CtxBilateralTrade.lemma_4_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:27:42.781599+00:00
-- url     : https://prove2.me/theorems/7d9f91d0-f4eb-5ad7-ac76-1f62cdea2cfb
-- title:
--   Lemma 4.5 (corrected: scale z ≥ 0) — a half-space cut shrinks every Steiner potential by 1 − (α/(1+2α))^d
-- statement:
--   Let $K\subseteq\mathbb R^d$ be convex, $x\in\mathbb B$ nonzero, and $H$ a (closed or open) half-space bounded by a hyperplane orthogonal to $x$ such that the length of $\mathrm{proj}(H,x)\cap\mathrm{proj}(K,x)$ is at least $\alpha$ times the length of $\mathrm{proj}(K,x)$, $\alpha\in[0,1]$. Then for every $0\le z\le\alpha\,\mathrm{width}(K,x)$: $\mathrm{Vol}((K\setminus H)+z\mathbb B)\le\bigl(1-(\tfrac{\alpha}{1+2\alpha})^d\bigr)\mathrm{Vol}(K+z\mathbb B)$.
--
--   Differences from the source:
--   - reading: proj(x, H) contains an α fraction of proj(x, K); z ≤ α width(K, x) → volume(proj H x ∩ proj K x) ≥ α · volume(proj K x) and ofReal z ≤ α · volume(proj K x), with Lebesgue measure on ℝ; reason: for convex K the projection is an interval whose length is width(K, x) (possibly ∞ for unbounded K), so this covers every convex K
--   - reading: direction x ∈ 𝔹 → x ∈ 𝔹 with x ≠ 0; reason: a direction is nonzero; at x = 0 every half-space is ∅ or ℝ^d and the claim fails for K of positive volume
--   - correction: for every z ≤ α width(K, x) → for every z with 0 ≤ z ≤ α width(K, x); reason: Steiner potentials are defined at scale z ∈ ℝ₊ (p. 7); for z < 0, z𝔹 = |z|𝔹 and the inequality fails: d = 1, K = [0,1], x = 1, H = {v ≤ 1/2}, α = 1/2, z = −100 gives Vol((K∖H)+z𝔹)/Vol(K+z𝔹) = 200.5/201 > 3/4 = 1 − (α/(1+2α))^d
--   - encoding: volumes Vol(·) in ℝ → Lebesgue (outer) measure `MeasureTheory.volume` valued in ℝ≥0∞, constants via `ENNReal.ofReal`; reason: Lean convention; on the bounded sets of the source the values are finite and equal
-- source:
--   Cosson, Fusco, Gupta, Leonardi, Paes Leme and Russo, Contextual Online Bilateral Trade, arXiv:2602.12903v1, Lemma 4.5, p. 12 (PDF p. 13); restated p. 26 (PDF p. 27)

import Definitions.hex_c9.hex_c9.Def_CtxBilateralTrade_Geom_steiner

open scoped RealInnerProductSpace Pointwise

namespace CtxBilateralTrade

/-- arXiv:2602.12903v1, Lemma 4.5, p. 12: for a convex `K ⊆ ℝ^d`, a nonzero direction `x ∈ 𝔹`
and a half-space `H` bounded by a hyperplane orthogonal to `x` whose projection covers at least
an `α ∈ [0, 1]` fraction of the projection of `K` (lengths are Lebesgue measures on `ℝ`, so
`volume (proj K x) = width(K, x)`, possibly `∞`), every scale `0 ≤ z ≤ α · width(K, x)` satisfies
`Vol((K \ H) + z𝔹) ≤ (1 - (α / (1 + 2α))^d) · Vol(K + z𝔹)`. -/
theorem lemma_4_5 {d : ℕ} (K : Set (Euc d)) (hK : Convex ℝ K) (x : Euc d) (hx0 : x ≠ 0)
    (hx1 : x ∈ unitBall d) (H : Set (Euc d)) (hH : IsHalfSpaceOrth x H) (α : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hfrac : ENNReal.ofReal α * MeasureTheory.volume (proj K x) ≤
      MeasureTheory.volume (proj H x ∩ proj K x))
    (z : ℝ) (hz0 : 0 ≤ z)
    (hz : ENNReal.ofReal z ≤ ENNReal.ofReal α * MeasureTheory.volume (proj K x)) :
    steiner (K \ H) z ≤ ENNReal.ofReal (1 - (α / (1 + 2 * α)) ^ d) * steiner K z := by sorry

end CtxBilateralTrade

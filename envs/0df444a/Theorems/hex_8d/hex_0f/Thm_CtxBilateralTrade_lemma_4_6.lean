-- Prove2me | Theorems.hex_8d.hex_0f.Thm_CtxBilateralTrade_lemma_4_6
-- name    : CtxBilateralTrade.lemma_4_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:27:38.73951+00:00
-- url     : https://prove2.me/theorems/8d0f064f-22a7-58ba-98ab-08a8b5664a36
-- title:
--   Lemma 4.6 (Weak overlap case, corrected: scale z ≥ 0) — a middle price cuts every potential with z ≤ width/2 by 1 − 4^{−d}
-- statement:
--   Let $K\subseteq\mathbb R^d$ be nonempty, compact and convex, $x\in\mathbb B$ nonzero, and $m=(\underline k+\overline k)/2$ the middle point of $\mathrm{proj}(K,x)=[\underline k,\overline k]$. For every $0\le z\le\tfrac12\mathrm{width}(K,x)$, both $K'=K\cap\{\langle v,x\rangle\le m\}$ and $K'=K\cap\{\langle v,x\rangle\ge m\}$ satisfy $\mathrm{Vol}(K'+z\mathbb B)\le(1-4^{-d})\mathrm{Vol}(K+z\mathbb B)$.
--
--   Differences from the source:
--   - generalization: the seller's region S_t (resp. buyer's B_t) of Algorithm 2 in the weak overlap case, middle point posted → any nonempty compact convex region K (resp. S, B), any context x ∈ 𝔹 and the step's data given as hypotheses; reason: in the weak overlap case the other agent accepts surely, so the update is the cut of S_t (resp. B_t) at its middle point according to the dominating agent's bit; the clauses of the source are the instances K = S_t and K = B_t, each for both outcomes
--   - reading: context x_t ∈ 𝔹 → x ∈ 𝔹 with x ≠ 0; reason: at x = 0 the cut is all of K and no decrease is possible; the source's contexts are taken of unit norm (Observation 2.1)
--   - correction: for every z ≤ ½ width(S_t, x_t) (resp. B_t) → for every z with 0 ≤ z ≤ ½ width(S_t, x_t) (resp. B_t); reason: Steiner potentials are defined at scale z ∈ ℝ₊ (p. 7); for z < 0, z𝔹 = |z|𝔹 and the inequality fails: d = 1, K = [0,1], x = 1, H = {v ≤ 1/2}, α = 1/2, z = −100 gives Vol((K∖H)+z𝔹)/Vol(K+z𝔹) = 200.5/201 > 3/4 = 1 − (α/(1+2α))^d
--   - encoding: volumes Vol(·) in ℝ → Lebesgue (outer) measure `MeasureTheory.volume` valued in ℝ≥0∞, constants via `ENNReal.ofReal`; reason: Lean convention; on the bounded sets of the source the values are finite and equal
-- source:
--   Cosson, Fusco, Gupta, Leonardi, Paes Leme and Russo, Contextual Online Bilateral Trade, arXiv:2602.12903v1, Lemma 4.6, p. 12 (PDF p. 13)

import Definitions.hex_c9.hex_c9.Def_CtxBilateralTrade_Geom_steiner

open scoped RealInnerProductSpace Pointwise

namespace CtxBilateralTrade

/-- arXiv:2602.12903v1, Lemma 4.6 (Weak overlap case), p. 12, in geometric form. If the posted
price is the middle point `m = (min proj(K, x) + max proj(K, x))/2` of the projection of a
nonempty compact convex region `K` (`K = S_t` for the seller's middle point, `K = B_t` for the
buyer's) along a nonzero context `x ∈ 𝔹`, then for every scale `0 ≤ z ≤ ½ width(K, x)` both possible
updates `K ∩ {⟨v, x⟩ ≤ m}` and `K ∩ {⟨v, x⟩ ≥ m}` satisfy
`Vol(K' + z𝔹) ≤ (1 - 4^{-d}) Vol(K + z𝔹)`. -/
theorem lemma_4_6 {d : ℕ} (K : Set (Euc d)) (hKc : IsCompact K) (hKcv : Convex ℝ K)
    (hKne : K.Nonempty) (x : Euc d) (hx0 : x ≠ 0) (hx1 : x ∈ unitBall d)
    (z : ℝ) (hz0 : 0 ≤ z) (hz : z ≤ width K x / 2) :
    steiner {v | v ∈ K ∧ ⟪v, x⟫ ≤ (projLow K x + projHigh K x) / 2} z ≤
        ENNReal.ofReal (1 - (1 / 4 : ℝ) ^ d) * steiner K z ∧
      steiner {v | v ∈ K ∧ (projLow K x + projHigh K x) / 2 ≤ ⟪v, x⟫} z ≤
        ENNReal.ofReal (1 - (1 / 4 : ℝ) ^ d) * steiner K z := by sorry

end CtxBilateralTrade

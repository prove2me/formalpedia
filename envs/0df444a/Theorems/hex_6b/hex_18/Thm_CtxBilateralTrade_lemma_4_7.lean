-- Prove2me | Theorems.hex_6b.hex_18.Thm_CtxBilateralTrade_lemma_4_7
-- name    : CtxBilateralTrade.lemma_4_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:27:39.759435+00:00
-- url     : https://prove2.me/theorems/6b18b8b0-159e-55b4-a283-b8767851b5a2
-- title:
--   Lemma 4.7 (Strong overlap case, corrected: scale z ≥ 0) — an accepted price cuts the seller's or the buyer's potential by 1 − 6^{−d}
-- statement:
--   Let $S,B\subseteq\mathbb R^d$ be nonempty, compact and convex, $x\in\mathbb B$, $[\underline s,\overline s]=\mathrm{proj}(S,x)$, $[\underline b,\overline b]=\mathrm{proj}(B,x)$, and assume the strong overlap case: neither [$\mathrm{width}(S,x)\ge\mathrm{width}(B,x)$ and $(\underline s+\overline s)/2\le\underline b$] nor [$\mathrm{width}(B,x)\ge\mathrm{width}(S,x)$ and $(\underline b+\overline b)/2\ge\overline s$]. If both agents accept $p$, i.e. $\langle s,x\rangle\le p\le\langle b,x\rangle$ for some $s\in S$, $b\in B$, then either $\mathrm{Vol}(S\cap\{\langle v,x\rangle\le p\}+z\mathbb B)\le(1-6^{-d})\mathrm{Vol}(S+z\mathbb B)$ for all $0\le z\le\tfrac14\mathrm{width}(S,x)$, or $\mathrm{Vol}(B\cap\{\langle v,x\rangle\ge p\}+z\mathbb B)\le(1-6^{-d})\mathrm{Vol}(B+z\mathbb B)$ for all $0\le z\le\tfrac14\mathrm{width}(B,x)$.
--
--   Differences from the source:
--   - generalization: S_t, B_t of Algorithm 2 (or Algorithm 4) in the strong overlap case, both agents accepting p_t → any nonempty compact convex region K (resp. S, B), any context x ∈ 𝔹 and the step's data given as hypotheses; reason: the strong overlap case of both algorithms is reached only when both weak-overlap tests fail, which is the Lean hypothesis (it already excludes well-separated projections); acceptance by both agents means ⟨s,x_t⟩ ≤ p_t ≤ ⟨b,x_t⟩ for the true s ∈ S_t, b ∈ B_t, and the updates are the two cuts; the Lean statement specializes to the source
--   - correction: for every z ≤ ¼ width(S_t, x_t) (resp. B_t) → for every z with 0 ≤ z ≤ ¼ width(S_t, x_t) (resp. B_t); reason: Steiner potentials are defined at scale z ∈ ℝ₊ (p. 7); for z < 0, z𝔹 = |z|𝔹 and the inequality fails: d = 1, K = [0,1], x = 1, H = {v ≤ 1/2}, α = 1/2, z = −100 gives Vol((K∖H)+z𝔹)/Vol(K+z𝔹) = 200.5/201 > 3/4 = 1 − (α/(1+2α))^d
--   - encoding: volumes Vol(·) in ℝ → Lebesgue (outer) measure `MeasureTheory.volume` valued in ℝ≥0∞, constants via `ENNReal.ofReal`; reason: Lean convention; on the bounded sets of the source the values are finite and equal
-- source:
--   Cosson, Fusco, Gupta, Leonardi, Paes Leme and Russo, Contextual Online Bilateral Trade, arXiv:2602.12903v1, Lemma 4.7, p. 13 (PDF p. 14)

import Definitions.hex_c9.hex_c9.Def_CtxBilateralTrade_Geom_steiner

open scoped RealInnerProductSpace Pointwise

namespace CtxBilateralTrade

/-- arXiv:2602.12903v1, Lemma 4.7 (Strong overlap case), p. 13, in geometric form. Let `S`, `B`
be nonempty compact convex confidence regions, `x ≠ 0` a context in `𝔹`, and suppose neither
weak-overlap condition of Algorithm 2 (and Algorithm 4) holds:
not [`width(S, x) ≥ width(B, x)` and `(s̲ + s̄)/2 ≤ b̲`] and not [`width(B, x) ≥ width(S, x)` and
`(b̲ + b̄)/2 ≥ s̄`]. If both agents accept the price `p` (`⟨s, x⟩ ≤ p ≤ ⟨b, x⟩` for the true `s ∈ S`,
`b ∈ B`), so that `S' = S ∩ {⟨v, x⟩ ≤ p}` and `B' = B ∩ {⟨v, x⟩ ≥ p}`, then
`Vol(S' + z𝔹) ≤ (1 - 6^{-d}) Vol(S + z𝔹)` for all `0 ≤ z ≤ ¼ width(S, x)`, or
`Vol(B' + z𝔹) ≤ (1 - 6^{-d}) Vol(B + z𝔹)` for all `0 ≤ z ≤ ¼ width(B, x)`. -/
theorem lemma_4_7 {d : ℕ} (S B : Set (Euc d)) (hSc : IsCompact S) (hScv : Convex ℝ S)
    (hSne : S.Nonempty) (hBc : IsCompact B) (hBcv : Convex ℝ B) (hBne : B.Nonempty)
    (x : Euc d) (hx0 : x ≠ 0) (hx1 : x ∈ unitBall d)
    (hnotweakS : ¬ (width B x ≤ width S x ∧
      (projLow S x + projHigh S x) / 2 ≤ projLow B x))
    (hnotweakB : ¬ (width S x ≤ width B x ∧
      projHigh S x ≤ (projLow B x + projHigh B x) / 2))
    (s b : Euc d) (hs : s ∈ S) (hb : b ∈ B) (p : ℝ)
    (hsacc : ⟪s, x⟫ ≤ p) (hbacc : p ≤ ⟪b, x⟫) :
    (∀ z : ℝ, 0 ≤ z → z ≤ width S x / 4 →
      steiner {v | v ∈ S ∧ ⟪v, x⟫ ≤ p} z ≤ ENNReal.ofReal (1 - (1 / 6 : ℝ) ^ d) * steiner S z) ∨
    (∀ z : ℝ, 0 ≤ z → z ≤ width B x / 4 →
      steiner {v | v ∈ B ∧ p ≤ ⟪v, x⟫} z ≤ ENNReal.ofReal (1 - (1 / 6 : ℝ) ^ d) * steiner B z) := by sorry

end CtxBilateralTrade

-- Prove2me | Theorems.hex_5d.hex_74.Thm_CtxBilateralTrade_lemma_5_1
-- name    : CtxBilateralTrade.lemma_5_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:27:44.394486+00:00
-- url     : https://prove2.me/theorems/5d7453ca-6601-519d-b086-358f365a0b52
-- title:
--   Lemma 5.1 (Refusing Unbalanced Prices) — a refused unbalanced price cuts the potential to 2^{−2^{i−1}}
-- statement:
--   Let $K\subseteq\mathbb R^d$ be nonempty, compact and convex, $x\in\mathbb B$, $T\ge1$ with $\mathrm{width}(K,x)\ge1/T$, $i\in\mathbb N$ the largest index with $\mathrm{width}(K,x)\le2^{-2^i}$, and $z=z_i=2^{-3\cdot2^i}/(16d)$. Seller: if $m$ solves $\mathrm{Vol}(\{v\in K+z\mathbb B:\langle v,x\rangle\ge m\})=2^{-2^{i-1}}\mathrm{Vol}(K+z\mathbb B)$ (Eq. (6)) and the seller refuses $m+z$, so that $K'=K\cap\{\langle v,x\rangle\ge m+z\}$, then $\mathrm{Vol}(K'+z\mathbb B)\le2^{-2^{i-1}}\mathrm{Vol}(K+z\mathbb B)$. Buyer: if $m$ solves $\mathrm{Vol}(\{v\in K+z\mathbb B:\langle v,x\rangle\le m\})=2^{-2^{i-1}}\mathrm{Vol}(K+z\mathbb B)$ (Eq. (7)) and the buyer refuses $m-z$, so that $K'=K\cap\{\langle v,x\rangle\le m-z\}$, the same bound holds.
--
--   Differences from the source:
--   - generalization: S_t (resp. B_t) of Algorithm 3 at a seller- (buyer-) dominating step whose unbalanced price is refused → any nonempty compact convex region K (resp. S, B), any context x ∈ 𝔹 and the step's data given as hypotheses; reason: S_t, B_t are nonempty compact convex; in the dominating case the max width of line 4 is the dominating region's width; refusal of m^S_t + z_{i_t} (resp. m^B_t − z_{i_t}) produces exactly the Lean cut; the Lean statement specializes to both clauses of the source
--   - encoding: i_t the largest index with width ≤ 2^{−2^{i_t}} (Algorithm 3, line 4; the regret sum starts at i = 0) → i ∈ ℕ with width K x ≤ 2^{−2^i} and 2^{−2^{i+1}} < width K x; exponents are real powers; reason: equivalent statement of 'largest index' for i ∈ ℕ; exponents read from the page image (the text layer drops superscripts)
--   - encoding: volumes Vol(·) in ℝ → Lebesgue (outer) measure `MeasureTheory.volume` valued in ℝ≥0∞, constants via `ENNReal.ofReal`; reason: Lean convention; on the bounded sets of the source the values are finite and equal
-- source:
--   Cosson, Fusco, Gupta, Leonardi, Paes Leme and Russo, Contextual Online Bilateral Trade, arXiv:2602.12903v1, Lemma 5.1, p. 16 (PDF p. 17); restated p. 28 (PDF p. 29)

import Definitions.hex_c9.hex_c9.Def_CtxBilateralTrade_Geom_steiner

open scoped RealInnerProductSpace Pointwise

namespace CtxBilateralTrade

/-- arXiv:2602.12903v1, Lemma 5.1 (Refusing Unbalanced Prices), p. 16, in geometric form. Let `K` be
the dominating agent's nonempty compact convex region, `x ≠ 0` a context in `𝔹` with
`width(K, x) ≥ 1/T`, `i ∈ ℕ` the index of Algorithm 3 (the largest with
`width(K, x) ≤ 2^{-2^i}`), and `z = z_i = 2^{-3·2^i}/(16d)`.
Seller: if `m` solves (6), `Vol({v ∈ K + z𝔹 | ⟨v, x⟩ ≥ m}) = 2^{-2^{i-1}} Vol(K + z𝔹)`, and the seller
refuses `m + z` (update `K ∩ {⟨v, x⟩ ≥ m + z}`), the new potential is at most
`2^{-2^{i-1}} Vol(K + z𝔹)`. Buyer: if `m` solves (7), `Vol({v ∈ K + z𝔹 | ⟨v, x⟩ ≤ m}) =
2^{-2^{i-1}} Vol(K + z𝔹)`, and the buyer refuses `m - z` (update `K ∩ {⟨v, x⟩ ≤ m - z}`), the same
bound holds. -/
theorem lemma_5_1 {d : ℕ} (K : Set (Euc d)) (hKc : IsCompact K) (hKcv : Convex ℝ K)
    (hKne : K.Nonempty) (x : Euc d) (hx0 : x ≠ 0) (hx1 : x ∈ unitBall d)
    (T : ℕ) (hT : 0 < T) (hwT : 1 / (T : ℝ) ≤ width K x) (i : ℕ)
    (hi_le : width K x ≤ (2 : ℝ) ^ (-((2 : ℝ) ^ (i : ℝ))))
    (hi_gt : (2 : ℝ) ^ (-((2 : ℝ) ^ ((i : ℝ) + 1))) < width K x)
    (z : ℝ) (hz : z = (2 : ℝ) ^ (-(3 * (2 : ℝ) ^ (i : ℝ))) / (16 * (d : ℝ))) (m : ℝ) :
    (MeasureTheory.volume {v | v ∈ K + z • unitBall d ∧ m ≤ ⟪v, x⟫} =
        ENNReal.ofReal ((2 : ℝ) ^ (-((2 : ℝ) ^ ((i : ℝ) - 1)))) * steiner K z →
      steiner {v | v ∈ K ∧ m + z ≤ ⟪v, x⟫} z ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-((2 : ℝ) ^ ((i : ℝ) - 1)))) * steiner K z) ∧
    (MeasureTheory.volume {v | v ∈ K + z • unitBall d ∧ ⟪v, x⟫ ≤ m} =
        ENNReal.ofReal ((2 : ℝ) ^ (-((2 : ℝ) ^ ((i : ℝ) - 1)))) * steiner K z →
      steiner {v | v ∈ K ∧ ⟪v, x⟫ ≤ m - z} z ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-((2 : ℝ) ^ ((i : ℝ) - 1)))) * steiner K z) := by sorry

end CtxBilateralTrade

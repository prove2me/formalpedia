-- Prove2me | Theorems.hex_9b.hex_4d.Thm_CtxBilateralTrade_lemma_5_2
-- name    : CtxBilateralTrade.lemma_5_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:28:29.820573+00:00
-- url     : https://prove2.me/theorems/9b4d97a3-973d-54a8-a1b5-278ee1ed7a2f
-- title:
--   Lemma 5.2 (Accepting Unbalanced Prices) — an accepted unbalanced price cuts the potential by 1 − 1/(10·2^{2^{i−1}})
-- statement:
--   Same setting as Lemma 5.1. Seller: if $m$ solves Eq. (6) and the seller accepts $m+z$, so that $K'=K\cap\{\langle v,x\rangle\le m+z\}$, then $\mathrm{Vol}(K'+z\mathbb B)\le\bigl(1-\frac1{10\cdot2^{2^{i-1}}}\bigr)\mathrm{Vol}(K+z\mathbb B)$. Buyer: if $m$ solves Eq. (7) and the buyer accepts $m-z$, so that $K'=K\cap\{\langle v,x\rangle\ge m-z\}$, the same bound holds.
--
--   Differences from the source:
--   - generalization: S_t (resp. B_t) of Algorithm 3 at a seller- (buyer-) dominating step whose unbalanced price is accepted → any nonempty compact convex region K (resp. S, B), any context x ∈ 𝔹 and the step's data given as hypotheses; reason: as for Lemma 5.1: acceptance of m^S_t + z_{i_t} (resp. m^B_t − z_{i_t}) produces exactly the Lean cut, and the Lean statement specializes to both clauses of the source
--   - encoding: i_t the largest index with width ≤ 2^{−2^{i_t}} (Algorithm 3, line 4; the regret sum starts at i = 0) → i ∈ ℕ with width K x ≤ 2^{−2^i} and 2^{−2^{i+1}} < width K x; exponents are real powers; reason: equivalent statement of 'largest index' for i ∈ ℕ; exponents read from the page image (the text layer drops superscripts)
--   - encoding: volumes Vol(·) in ℝ → Lebesgue (outer) measure `MeasureTheory.volume` valued in ℝ≥0∞, constants via `ENNReal.ofReal`; reason: Lean convention; on the bounded sets of the source the values are finite and equal
-- source:
--   Cosson, Fusco, Gupta, Leonardi, Paes Leme and Russo, Contextual Online Bilateral Trade, arXiv:2602.12903v1, Lemma 5.2, p. 16 (PDF p. 17); restated p. 28 (PDF p. 29)

import Definitions.hex_c9.hex_c9.Def_CtxBilateralTrade_Geom_steiner

open scoped RealInnerProductSpace Pointwise

namespace CtxBilateralTrade

/-- arXiv:2602.12903v1, Lemma 5.2 (Accepting Unbalanced Prices), p. 16, in geometric form. Same
setting as Lemma 5.1. Seller: if `m` solves (6) and the seller accepts `m + z` (update
`K ∩ {⟨v, x⟩ ≤ m + z}`), the new potential is at most `(1 - 1/(10 · 2^{2^{i-1}})) Vol(K + z𝔹)`.
Buyer: if `m` solves (7) and the buyer accepts `m - z` (update `K ∩ {⟨v, x⟩ ≥ m - z}`), the same
bound holds. -/
theorem lemma_5_2 {d : ℕ} (K : Set (Euc d)) (hKc : IsCompact K) (hKcv : Convex ℝ K)
    (hKne : K.Nonempty) (x : Euc d) (hx0 : x ≠ 0) (hx1 : x ∈ unitBall d)
    (T : ℕ) (hT : 0 < T) (hwT : 1 / (T : ℝ) ≤ width K x) (i : ℕ)
    (hi_le : width K x ≤ (2 : ℝ) ^ (-((2 : ℝ) ^ (i : ℝ))))
    (hi_gt : (2 : ℝ) ^ (-((2 : ℝ) ^ ((i : ℝ) + 1))) < width K x)
    (z : ℝ) (hz : z = (2 : ℝ) ^ (-(3 * (2 : ℝ) ^ (i : ℝ))) / (16 * (d : ℝ))) (m : ℝ) :
    (MeasureTheory.volume {v | v ∈ K + z • unitBall d ∧ m ≤ ⟪v, x⟫} =
        ENNReal.ofReal ((2 : ℝ) ^ (-((2 : ℝ) ^ ((i : ℝ) - 1)))) * steiner K z →
      steiner {v | v ∈ K ∧ ⟪v, x⟫ ≤ m + z} z ≤
        ENNReal.ofReal (1 - 1 / (10 * (2 : ℝ) ^ ((2 : ℝ) ^ ((i : ℝ) - 1)))) * steiner K z) ∧
    (MeasureTheory.volume {v | v ∈ K + z • unitBall d ∧ ⟪v, x⟫ ≤ m} =
        ENNReal.ofReal ((2 : ℝ) ^ (-((2 : ℝ) ^ ((i : ℝ) - 1)))) * steiner K z →
      steiner {v | v ∈ K ∧ m - z ≤ ⟪v, x⟫} z ≤
        ENNReal.ofReal (1 - 1 / (10 * (2 : ℝ) ^ ((2 : ℝ) ^ ((i : ℝ) - 1)))) * steiner K z) := by sorry

end CtxBilateralTrade

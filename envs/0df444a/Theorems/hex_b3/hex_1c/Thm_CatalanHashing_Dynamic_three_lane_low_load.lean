-- Prove2me | Theorems.hex_b3.hex_1c.Thm_CatalanHashing_Dynamic_three_lane_low_load
-- name    : CatalanHashing.Dynamic.three_lane_low_load
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T15:09:05.081431+00:00
-- url     : https://prove2.me/theorems/b31c034a-6794-5ff2-91e3-d60e1bad6d6f
-- title:
--   A dynamic low-load dictionary in three cyclic lanes, with deletions and per-window scan bounds
-- statement:
--   Start with three empty cyclic arrays, each of length $G$, a power of two. During a window the input contributes at most $G/64$ words of insertions and deletion keys. Only one inserted copy of a key can be live. Deleting an absent buffer key returns a miss; a boundary clears all three arrays. For every fixed valid trace, completed prefix lookups return the exact current buffer value, and a full cycle decides the lookup.
--
--   For every $\delta>0$ the expected sum of the forward group counts for updates, maintenance and prefix lookups in a window is bounded by a constant times the sum of its operation budgets: one for a negative query, item length for a positive query, and item length times $\max(1,\log_2 |x|)^{1+\delta}$ for an update. The storage consists of one word and a constant number of metadata bits per cell, plus $O(\log^2 N)$ global words.
-- source:
--   Conway, Komlós and Kuszmaul, Catalan Hashing, Lemma 8.1 and Appendix C. https://arxiv.org/html/2611.05235v1#A3

import Definitions.hex_f0.hex_93.Def_CatalanHashing_Dynamic_ThreeLaneBuffer
open MeasureTheory
open scoped NNReal ENNReal

namespace CatalanHashing.Dynamic
open WindowRouting ThreeLaneBuffer

/-- Native form of the paper's low-load deletion lemma. Only three equal-size
lanes are available. A boundary operation resets them to empty. -/
theorem three_lane_low_load :
    ∀ δ : ℝ, 0 < δ → ∃ A : ℝ≥0, ∃ cw b cg : ℕ,
    ∀ N : ℕ, 1 ≤ N → ∀ w : ℕ, (cw : ℝ) * Real.logb 2 N ≤ w →
    ∀ G : ℕ, [NeZero G] → (∃ p : ℕ, G=2^p) → G ≤ N →
    ∀ T : ℕ, 0 < T → 64*T ≤ G →
    ∃ P : Buffer G w b, ∀ ε : ℝ, 0 < ε → ε < 1/2 → ∀ σ : List (Op w), Valid N ε σ →
      (∀ᵐ ω ∂(omegaMeasure w), ∀ i : Fin σ.length, nativeAt P T (globalAllowance N cg) σ ω i) ∧
      ∀ e : ℕ, let I := windowIndices T σ e
        64*(∑ i ∈ I, σ[i].rebuildWords) ≤ G →
        ∃ u β : Fin σ.length → Omega w → ℕ,
          (∀ᵐ ω ∂(omegaMeasure w), ∀ i ∈ I, nativeCost P T (globalAllowance N cg) σ ω i (u i ω) (β i ω)) ∧
          (∫⁻ ω, ∑ i ∈ I, ((u i ω + β i ω + 1 : ℕ) : ℝ≥0∞) ∂(omegaMeasure w)) ≤
            (A : ℝ≥0∞) * ∑ i ∈ I, ENNReal.ofReal (budget 1 δ (liveBefore σ i) σ[i]) := by sorry

end CatalanHashing.Dynamic

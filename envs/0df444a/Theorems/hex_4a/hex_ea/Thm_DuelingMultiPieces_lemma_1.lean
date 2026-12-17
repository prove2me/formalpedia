-- Prove2me | Theorems.hex_4a.hex_ea.Thm_DuelingMultiPieces_lemma_1
-- name    : DuelingMultiPieces.lemma_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:44:52.687268+00:00
-- url     : https://prove2.me/theorems/4aeae1f0-1772-516b-8b64-dc35efb695f0
-- title:
--   Lemma 1 — transport to another Alice density (uniform-Alice reduction)
-- statement:
--   Let $0<\delta\le\Delta$, $v^1_A,v^1_B,v^2_A\in V(\delta,\Delta)$ and $(S^1_A,S^1_B)$ a strategy pair in the k-cut game ($k\ge1$) or in the measurable-cut game. Then there are a density $v^2_B$ with values in $[\delta^2/\Delta,\Delta^2/\delta]$ on $[0,1]$ and $\int_0^1v^2_B=1$, and a strategy pair $(S^2_A,S^2_B)$ in the same game such that at every horizon $T$ and every round $t<T$, Bob's choice, Alice's utility and Bob's utility are identical under $(v^1_A,v^1_B,S^1_A,S^1_B)$ and $(v^2_A,v^2_B,S^2_A,S^2_B)$.
--
--   Differences from the source:
--   - reading: a density v²_B : [0,1] → [δ²/Δ, Δ²/δ] → v²_B integrable on [0,1], values in [δ²/Δ, Δ²/δ] there, ∫₀¹ v²_B = 1; reason: densities of the model are normalized (p. 2); the transported density v¹_B∘f⁻¹·(f⁻¹)′ integrates to 1 (eq. (15), p. 23)
--   - encoding: 'in either the k-cut or measurable-cut model' → a conjunction: every k-cut game with k ≥ 1, and the measurable-cut game; reason: Lean convention; k ∈ ℕ* (p. 3)
--   - reading: 'the sequence of Bob's choices and the realized utilities are identical' → Bob's bin, Alice's utility and Bob's utility agree in every round t < T, for every horizon T; reason: strategies take the horizon as input (p. 9), so the identity is required at every horizon
--   - encoding: k cuts and any grouping of the k+1 intervals into two pieces → the alternating partition of a cut vector 0 ≤ x_1 ≤ … ≤ x_k ≤ 1 (kCutGame k); reason: the paper's own convention, without loss of generality (p. 8): fewer cuts by repeating points
--   - encoding: two Lebesgue-measurable pieces partitioning [0,1] → a NullMeasurableSet S (Lebesgue measure), pieces S ∩ [0,1] and [0,1] \ S; reason: Lean convention; null-measurable sets are exactly the Lebesgue-measurable sets
--   - encoding: rounds t = 1,…,T and all T-round histories consistent with (S_A, S_B) → rounds t = 0,…,T−1 of the unique history `history G SA SB T` the deterministic pair plays; reason: Lean convention; a pair of pure strategies has exactly one T-round history (p. 9)
-- source:
--   Brânzei and Phillips, Dueling over Multiple Pieces of Dessert, arXiv:2602.11486v1, Lemma 1, p. 9

import Mathlib
import Definitions.hex_d9.hex_0f.Def_DuelingMultiPieces_Model
import Definitions.hex_1f.hex_97.Def_DuelingMultiPieces_RepeatedGame

namespace DuelingMultiPieces

open MeasureTheory Set

/-- **Lemma 1** (Brânzei and Phillips, Dueling over Multiple Pieces of Dessert, arXiv:2602.11486v1, Lemma 1, p. 9; proof in Appendix A, pp. 22–23). Let `v¹_A, v¹_B ∈ V` and
`(S¹_A, S¹_B)` be a strategy pair in the k-cut or the measurable-cut game. For every `v²_A ∈ V`
there are a density `v²_B : [0,1] → [δ²/Δ, Δ²/δ]` and a strategy pair `(S²_A, S²_B)` such that
Bob's choices and the realized utilities are identical under `(v¹_A, v¹_B, S¹_A, S¹_B)` and
`(v²_A, v²_B, S²_A, S²_B)`.

**Formalization Note.** The first conjunct is the k-cut game for every `k ≥ 1`, the second the
measurable-cut game. "Identical" is round by round at every horizon `T`: Bob's bin, Alice's
utility and Bob's utility in round `t < T`. `v²_B` is a density of the paper's model (normalized,
`∫₀¹ v²_B = 1`) with values in `[δ²/Δ, Δ²/δ]` on `[0,1]`. -/
theorem lemma_1 (δ Δ : ℝ) (hδ : 0 < δ) (hδΔ : δ ≤ Δ) :
    (∀ k : ℕ, 1 ≤ k →
      ∀ vA₁ vB₁ vA₂ : ℝ → ℝ, IsDensity δ Δ vA₁ → IsDensity δ Δ vB₁ → IsDensity δ Δ vA₂ →
      ∀ (SA₁ : AliceStrategy (kCutGame k)) (SB₁ : BobStrategy (kCutGame k)),
        ∃ vB₂ : ℝ → ℝ, IsDensity (δ ^ 2 / Δ) (Δ ^ 2 / δ) vB₂ ∧
          ∃ (SA₂ : AliceStrategy (kCutGame k)) (SB₂ : BobStrategy (kCutGame k)),
            ∀ T t : ℕ, t < T →
              bobBin (kCutGame k) SA₂ SB₂ T t = bobBin (kCutGame k) SA₁ SB₁ T t ∧
              aliceUtil (kCutGame k) vA₂ SA₂ SB₂ T t = aliceUtil (kCutGame k) vA₁ SA₁ SB₁ T t ∧
              bobUtil (kCutGame k) vB₂ SA₂ SB₂ T t = bobUtil (kCutGame k) vB₁ SA₁ SB₁ T t) ∧
    (∀ vA₁ vB₁ vA₂ : ℝ → ℝ, IsDensity δ Δ vA₁ → IsDensity δ Δ vB₁ → IsDensity δ Δ vA₂ →
      ∀ (SA₁ : AliceStrategy (measCutGame)) (SB₁ : BobStrategy (measCutGame)),
        ∃ vB₂ : ℝ → ℝ, IsDensity (δ ^ 2 / Δ) (Δ ^ 2 / δ) vB₂ ∧
          ∃ (SA₂ : AliceStrategy (measCutGame)) (SB₂ : BobStrategy (measCutGame)),
            ∀ T t : ℕ, t < T →
              bobBin (measCutGame) SA₂ SB₂ T t = bobBin (measCutGame) SA₁ SB₁ T t ∧
              aliceUtil (measCutGame) vA₂ SA₂ SB₂ T t = aliceUtil (measCutGame) vA₁ SA₁ SB₁ T t ∧
              bobUtil (measCutGame) vB₂ SA₂ SB₂ T t = bobUtil (measCutGame) vB₁ SA₁ SB₁ T t) := by sorry

end DuelingMultiPieces

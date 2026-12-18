-- Prove2me | Theorems.hex_b1.hex_ce.Thm_ReputationExit_lemma_B2
-- name    : ReputationExit.lemma_B2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:55:40.859986+00:00
-- url     : https://prove2.me/theorems/b1ce87d6-e7ba-5eaf-8c78-a2df2b74c993
-- title:
--   Lemma B.2 (corrected: discount-factor domain) — strict single-crossing implication for discounted sums
-- statement:
--   Let $b_t$ be bounded, not identically zero, and negative exactly before a natural threshold $T$. For $0<\delta_1<\delta_2<1$, nonnegativity of $\sum_t\delta_1^t b_t$ implies strict positivity of $\sum_t\delta_2^t b_t$.
--
--   Differences from the source:
--   - correction: any delta1 < delta2 → 0 < delta1 < delta2 < 1; reason: the appendix setting and the proof on p. 40 require discount factors; excluded cases: non-discount real values where the series may diverge
-- source:
--   arXiv:2404.18884v8, Lemma B.2, p. 40

import Definitions.hex_23.hex_cc.Def_ReputationExit_Discounted

set_option autoImplicit false

namespace ReputationExit

open Set

/-- Luo, arXiv:2404.18884v8, Lemma B.2, p. 40. -/
theorem lemma_B2 (b : ℕ → ℝ)
    (hbounded : ∃ B : ℝ, ∀ t, |b t| ≤ B)
    (hnonzero : ∃ t, b t ≠ 0)
    (hcross : ∃ T : ℕ, ∀ t, b t < 0 ↔ t < T)
    {δ₁ δ₂ : ℝ} (hδ₁ : δ₁ ∈ Set.Ioo (0 : ℝ) 1) (hδ₂ : δ₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hlt : δ₁ < δ₂) (hnonneg : 0 ≤ ∑' t : ℕ, δ₁ ^ t * b t) :
    0 < ∑' t : ℕ, δ₂ ^ t * b t := by sorry

end ReputationExit

-- Prove2me | Theorems.hex_56.hex_96.Thm_NearlyOptimalListLabeling_lemma26
-- name    : NearlyOptimalListLabeling.lemma26
-- status  : Open
-- author  : @ajhconway
-- created : 2026-12-03T22:01:57.297275+00:00
-- url     : https://prove2.me/theorems/5696324c-8215-5112-b6ae-58b3c9422e00
-- title:
--   Lemma 26 — inserting a dense phase via the half-full regime
-- statement:
--   Suppose a nondecreasing $t\ge1$ bounds the per-insertion amortized expected cost of inserting $n'$ items into an empty array of $2n'$ slots for every $n'\ge1$. Let $0<\delta\le1/2$, let $s=\lfloor(1-\delta)m\rfloor$, and let $b=\lceil\delta m/3\rceil$. Starting from $s$ items, the expected cost to prepare the array and complete a phase of $b$ insertions is
--   $$
--   O\!\left(b\,\frac{t(m)+1}{\delta}\right).
--   $$
--
--   The Lean bound includes the relocation needed to start from a specified layout. It states the full-phase guarantee quantified in the Appendix A proof.
--
--   **Formalization note.** Section 2 uses a prefix convention, while the Appendix A proof charges the initial rearrangement to a complete phase. Lean records the proof's accounting as a bound for exactly $\lceil\delta m/3\rceil$ insertions, including setup from any given layout, with one constant for all admissible $m,\delta$. The new Appendix A bridge supplies the mixed-update bound on every prefix from this guarantee and the half-array premise.
-- source:
--   Bender et al., Nearly Optimal List Labeling, arXiv:2405.00807v1, Appendix A, pp. 34–35. https://arxiv.org/pdf/2405.00807v1#page=35

import Definitions.hex_24.hex_45.Def_NearlyOptimalListLabeling_Problem

namespace NearlyOptimalListLabeling

theorem lemma26 (t : ℕ → ℝ) (hm : Monotone t) (ht : ∀ n, 1 ≤ t n)
    (hhalf : HalfArrayBound t) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 0 < m → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      let s := ⌊(1 - δ) * m⌋₊
      let b := ⌈δ * m / 3⌉₊
      CompletionBound m s b (C * b * (t m + 1) / δ) := by sorry

end NearlyOptimalListLabeling

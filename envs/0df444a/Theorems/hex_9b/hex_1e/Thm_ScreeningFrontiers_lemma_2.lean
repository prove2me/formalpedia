-- Prove2me | Theorems.hex_9b.hex_1e.Thm_ScreeningFrontiers_lemma_2
-- name    : ScreeningFrontiers.lemma_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:58.547686+00:00
-- url     : https://prove2.me/theorems/9b1e32e5-a696-534c-8234-d60c5bd80ede
-- title:
--   Lemma 2 — (Downward-IC) has a monotone optimal solution
-- statement:
--   In the finite program (Downward-IC) with full-support $\mu$ and redistributive $\lambda$, there is an optimal solution $(a,p)$ with $a_1\le a_2\le\dots\le a_n$.
--
--   Differences from the source:
--   - reading: "for any type distribution µ" → µ with full support (µᵢ > 0); reason: p. 25: "Without loss, suppose that µ has full support" sets up the program
--   - encoding: allocation space A ⊂ ℝ compact → A compact and nonempty; reason: excludes only the empty allocation space
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, Lemma 2, p. 25

import Mathlib
import Definitions.hex_5e.hex_0e.Def_ScreeningFrontiers_DownwardICProgram

open Set

namespace ScreeningFrontiers

/-- **Lemma 2** (arXiv:2602.20087v2, Lemma 2, p. 25). For any type distribution `µ` and any
redistributive welfare weights `λ`, there exists an optimal solution to (Downward-IC) such that
`a₁ ≤ a₂ ≤ ⋯ ≤ aₙ`. -/
theorem lemma_2 {n : ℕ} (v : ℝ → ℝ → ℝ) (A : Set ℝ) (t μ lam : Fin n → ℝ)
    (hS : IsFiniteProgramSetting v A t μ lam) :
    ∃ a p : Fin n → ℝ, IsProgOptimal v A t μ lam a p ∧ Monotone a := by sorry

end ScreeningFrontiers

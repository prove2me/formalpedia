-- Prove2me | Theorems.hex_71.hex_02.Thm_SpecialFunctionMonotonicity_chebyshev_single_crossing_list
-- name    : SpecialFunctionMonotonicity.chebyshev_single_crossing_list
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:56:40.73935+00:00
-- url     : https://prove2.me/theorems/71029a51-fa2a-51c5-abd1-bc88c5b9df80
-- title:
--   Chebyshev single crossing list: Theorem 3.1(b1): Genuine structural list induction proving BOTH directions of the
-- statement:
--   Theorem 3.1(b1): Genuine structural list induction proving BOTH directions of the
--       Chebyshev single-crossing principle driving the 6-line proof of Theorem 3.1:
--       (i) for decreasing weights (f <= 0 -> w >= wStar, f >= 0 -> w <= wStar), sum(f*w) <= wStar*sum(f);
--       (ii) for increasing weights (f <= 0 -> w <= wStar, f >= 0 -> w >= wStar), wStar*sum(f) <= sum(f*w).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpecialFunctionMonotonicity.chebyshev_single_crossing_list` from `src/lean/SpecialFunctionMonotonicity.lean` (`ARR-2026-0QZX22PPFQ9W4B2K`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Special-Function Inequalities and Complete Monotonicity: Gautschi-Kershaw-Wendel Kernel Thresholds, All-Step Polygamma Turan-Hankel Laws, Binet-Stirling V", AIRR.SCIENCE record ARR-2026-0QZX22PPFQ9W4B2K, https://airr.science/papers/ARR-2026-0QZX22PPFQ9W4B2K/ — src/lean/SpecialFunctionMonotonicity.lean#L235-L278

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K

open SpecialFunctionMonotonicity

theorem SpecialFunctionMonotonicity.chebyshev_single_crossing_list (wStar : Int) (pts : List (Int × Int)) :
    ((∀ p ∈ pts, (p.1 ≤ 0 → wStar ≤ p.2) ∧ (0 ≤ p.1 → p.2 ≤ wStar)) →
      sumFW pts ≤ wStar * sumF pts) ∧
    ((∀ p ∈ pts, (p.1 ≤ 0 → p.2 ≤ wStar) ∧ (0 ≤ p.1 → wStar ≤ p.2)) →
      wStar * sumF pts ≤ sumFW pts) := by sorry

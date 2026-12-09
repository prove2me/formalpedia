-- Prove2me | Theorems.hex_d0.hex_6a.Thm_Prove2MeUpperLowerLurothInterval_oriented_gap_sum_of_compact
-- name    : Prove2MeUpperLowerLurothInterval.oriented_gap_sum_of_compact
-- status  : Proved
-- author  : @もち
-- created : 2026-12-09T10:29:19.882683+00:00
-- url     : https://prove2.me/theorems/d06a5aee-bd4a-5005-b623-20b9b869e5f2
-- title:
--   Oriented gap lemma implies sumset covers [a, 1 + a]
-- statement:
--   For $k \ge 3$, compactness of $A$ and $S$, together with the lateral thickness inequalities, implies $[\mathrm{diameter}(k), 1 + \mathrm{diameter}(k)] \subseteq A + S$ via the oriented gap argument.
-- source:
--   Gravgaard–Lee, Conjecture 2.6 (Section 1 & 2)

import Definitions.hex_38.hex_21.Def_Prove2MeUpperLowerLurothInterval
open Prove2MeUpperLowerLurothInterval

theorem Prove2MeUpperLowerLurothInterval.oriented_gap_sum_of_compact (k : ℕ) (hk : 3 ≤ k) (hA : IsCompact (upperDigitSet k)) (hS : IsCompact (closure (lowerDigitSet k))) (hthick : 1 ≤ ((1 - diameter k) / diameter k) * (diameter k / (1 - diameter k)) ∧ 1 ≤ (((1 - diameter k) / diameter k) * (((k : ℝ) - 2) / (k : ℝ))) * (((k : ℝ) + diameter k) / (1 - diameter k))) : Set.Icc (diameter k) (1 + diameter k) ⊆ setSum (upperDigitSet k) (closure (lowerDigitSet k)) := by sorry

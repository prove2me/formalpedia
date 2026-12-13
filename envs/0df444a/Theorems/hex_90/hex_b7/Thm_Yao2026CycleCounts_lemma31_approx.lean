-- Prove2me | Theorems.hex_90.hex_b7.Thm_Yao2026CycleCounts_lemma31_approx
-- name    : Yao2026CycleCounts.lemma31_approx
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:05:15.942727+00:00
-- url     : https://prove2.me/theorems/90b7e102-d4b2-59ca-a67d-42ae2391151f
-- title:
--   Lemma 3.1(b): |a_N(m) - a(m)| <= C N^(alpha-1)
-- statement:
--   For 0 < alpha < 1 there is C with |a_N(m) - a(m)| <= C N^(alpha-1) for all N and 0 <= m <= N/2.
-- source:
--   X. Yao, Cycle Counts in a Geometric Random Graph on the Discrete Circle, arXiv:2612.12726 (2026), Section 3, Lemma 3.1

import Definitions.hex_d5.hex_2b.Def_Yao2026CycleCounts_Defs
import Mathlib

namespace Yao2026CycleCounts

open Finset Filter Topology

theorem lemma31_approx {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, ∀ (n m : ℕ), 2 * m ≤ n + 1 →
      |aN (n + 1) α (m : ZMod (n + 1)) - aInt α m| ≤ C * ((n : ℝ) + 1) ^ (α - 1) := by
  sorry

end Yao2026CycleCounts

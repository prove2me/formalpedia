-- Prove2me | Theorems.hex_ac.hex_8e.Thm_Yao2026CycleCounts_lemma31_bound
-- name    : Yao2026CycleCounts.lemma31_bound
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:05:03.229399+00:00
-- url     : https://prove2.me/theorems/ac8e0573-6c54-5224-8e6b-97846a6ca0b1
-- title:
--   Lemma 3.1(a): |a_N(m)| <= C (1+|m|)^(alpha-1)
-- statement:
--   For 0 < alpha < 1 there is C with |a_N(m)| <= C (1 + rho(0,m))^(alpha-1) for all N and m.
-- source:
--   X. Yao, Cycle Counts in a Geometric Random Graph on the Discrete Circle, arXiv:2612.12726 (2026), Section 3, Lemma 3.1

import Definitions.hex_d5.hex_2b.Def_Yao2026CycleCounts_Defs
import Mathlib

namespace Yao2026CycleCounts

open Finset Filter Topology

theorem lemma31_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, ∀ (n : ℕ) (m : ZMod (n + 1)),
      |aN (n + 1) α m| ≤ C * (1 + (rho 0 m : ℝ)) ^ (α - 1) := by
  sorry

end Yao2026CycleCounts

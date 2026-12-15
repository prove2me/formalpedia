-- Prove2me | Theorems.hex_c8.hex_ac.Thm_Gadjev2026Hardy_lem_pos_i2
-- name    : Gadjev2026Hardy.lem_pos_i2
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:06:01.720263+00:00
-- url     : https://prove2.me/theorems/c8ac44dc-2c3d-5fff-8720-ee1a83385001
-- title:
--   Lemma 2.11: a uniform positive lower bound for i >= 2
-- statement:
--   For p > 2 there is c > 0 such that for every i >= 2, 2q^2 - 3/4 + 2q/(3 i^(2/q)) - 2q/i^(1+1/q) - q^2/i^(1/q) - (ln^2 i - q ln i + 3q^2/2)/(2q i^(1/q)) > c.
-- source:
--   I. Gadjev, Two-Sided Estimates for the Best Constant in the Finite Hardy Inequality in l_p, arXiv:2612.13332 (2026), Lemma 2.11

import Definitions.hex_32.hex_49.Def_Gadjev2026Hardy_Defs
import Mathlib

namespace Gadjev2026Hardy

open Finset Real Filter

theorem lem_pos_i2 {p : ℝ} (hp : 2 < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ i : ℕ, 2 ≤ i →
      c < 2 * conjExp p ^ 2 - 3 / 4 + 2 * conjExp p / (3 * (i : ℝ) ^ (2 / conjExp p)) -
        2 * conjExp p / (i : ℝ) ^ (1 + 1 / conjExp p) - conjExp p ^ 2 / (i : ℝ) ^ (1 / conjExp p) -
        (Real.log i ^ 2 - conjExp p * Real.log i + 3 / 2 * conjExp p ^ 2) /
          (2 * conjExp p * (i : ℝ) ^ (1 / conjExp p)) := by
  sorry

end Gadjev2026Hardy

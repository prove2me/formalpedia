-- Prove2me | Theorems.hex_cb.hex_22.Thm_Gadjev2026Hardy_lem_pos_i1
-- name    : Gadjev2026Hardy.lem_pos_i1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:06:14.556991+00:00
-- url     : https://prove2.me/theorems/cb228aad-2606-56b0-af90-4c102a8493ae
-- title:
--   Lemma 2.12: the i = 1 term exceeds 3/32
-- statement:
--   For p > 2 and n >= 2, (ln^2 2 + 2q^2)/2^(1/q) + (2/3) q/2^(3/q) - ln^2 2 - 2q sum_{k=2}^n k^(-1-2/q) - (ln^2 2 - q ln 2 + 3q^2/2)/(q 2^(1+2/q)) > 3/32.
-- source:
--   I. Gadjev, Two-Sided Estimates for the Best Constant in the Finite Hardy Inequality in l_p, arXiv:2612.13332 (2026), Lemma 2.12

import Definitions.hex_32.hex_49.Def_Gadjev2026Hardy_Defs
import Mathlib

namespace Gadjev2026Hardy

open Finset Real Filter

theorem lem_pos_i1 {p : ℝ} (hp : 2 < p) {n : ℕ} (hn : 2 ≤ n) :
    3 / 32 < (Real.log 2 ^ 2 + 2 * conjExp p ^ 2) / (2 : ℝ) ^ (1 / conjExp p) +
      2 / 3 * (conjExp p / (2 : ℝ) ^ (3 / conjExp p)) - Real.log 2 ^ 2 -
      2 * conjExp p * ∑ k ∈ Icc 2 n, 1 / (k : ℝ) ^ (1 + 2 / conjExp p) -
      (Real.log 2 ^ 2 - conjExp p * Real.log 2 + 3 / 2 * conjExp p ^ 2) /
        (conjExp p * (2 : ℝ) ^ (1 + 2 / conjExp p)) := by
  sorry

end Gadjev2026Hardy

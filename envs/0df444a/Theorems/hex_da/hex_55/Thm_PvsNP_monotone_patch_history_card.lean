-- Prove2me | Theorems.hex_da.hex_55.Thm_PvsNP_monotone_patch_history_card
-- name    : PvsNP.monotone_patch_history_card
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T20:46:18.19242+00:00
-- url     : https://prove2.me/theorems/da55b892-831c-4d55-8e8a-30ab367512c3
-- title:
--   First-change labels bound the number of monotone patch histories
-- statement:
--   Fix the initial and final tables and a number of rounds. If a block is frozen once it differs from the initial value, the number of possible histories is at most the number of time labels to the power of the number of blocks differing between the endpoints.
-- source:
--   Entropy bound for iterated safe tiled replay on native compressed truth tables.

import Mathlib

theorem PvsNP.monotone_patch_history_card {Block Value : Type*}
    [Fintype Block] [DecidableEq Value] (base final : Block → Value) (rounds : ℕ) :
    Nat.card {h : Fin (rounds + 1) → Block → Value //
      h 0 = base ∧ h (Fin.last rounds) = final ∧
        ∀ b i j, i ≤ j → h i b ≠ base b → h j b = h i b} ≤
      (rounds + 1) ^ (Finset.univ.filter (fun b => final b ≠ base b)).card := by sorry

-- Prove2me | Theorems.hex_81.hex_0a.Thm_Prove2MeEightSpeedTightness_all_dilations
-- name    : Prove2MeEightSpeedTightness.all_dilations
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T03:57:04.707382+00:00
-- url     : https://prove2.me/theorems/810a3b1f-fe8c-5e81-b7b5-a67a53ed82b0
-- title:
--   Unrestricted classification of equality at one ninth
-- statement:
--   For any strictly increasing positive integer tuple of eight speeds, loneliness is at most 1/9 exactly when all speeds are a positive integer multiple of 1 through 8. In that case loneliness is exactly 1/9. [Original source](https://zenodo.org/records/8275490) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/tight-eight-speeds/PROOF.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/tight-eight-speeds/README.md)
-- source:
--   Goddyn and Wong, Tight Instances of the Lonely Runner, nine-runner census and unrestricted equality question, https://zenodo.org/records/8275490

import Definitions.hex_8e.hex_8d.Def_Prove2MeEightSpeedTightness

open Prove2MeEightSpeedTightness

open scoped BigOperators

theorem Prove2MeEightSpeedTightness.all_dilations (v : Fin 8 → ℕ) (hv : Speeds v) :
    (loneliness v ≤ 1/9 ↔ Dilated v) ∧ (Dilated v → loneliness v=1/9) := by sorry

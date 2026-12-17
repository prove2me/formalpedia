-- Prove2me | Theorems.hex_8a.hex_3d.Thm_WangZeng2026_tournament_spec
-- name    : WangZeng2026.tournament_spec
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T23:00:16.646627+00:00
-- url     : https://prove2.me/theorems/8a3d2652-d9b6-515d-b75e-adc60c9b1e22
-- title:
--   The tournament on Z/(2k+3) is loopless, has no opposite arcs, and every vertex has out-degree k + 1
-- statement:
--   For every k, tournament k is loopless, never has both x -> y and y -> x, and every vertex has exactly k + 1 out-neighbours.
-- source:
--   P. Wang and Q. Zeng, A linear bound for a digraph splitting problem of Alon, arXiv:2612.24977 (2026), Section 5, the tournament example

import Definitions.hex_29.hex_fb.Def_WangZeng2026_Defs
import Mathlib

namespace WangZeng2026

open Finset

theorem tournament_spec (k : ℕ) :
    Loopless (tournament k) ∧ (∀ x y, tournament k x y → ¬ tournament k y x) ∧
      ∀ x, outIn (tournament k) x univ = k + 1 := by
  sorry

end WangZeng2026

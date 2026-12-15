-- Prove2me | Theorems.hex_7f.hex_a6.Thm_Erdos307_prod_pos_of
-- name    : Erdos307.prod_pos_of
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:54:14.782241+00:00
-- url     : https://prove2.me/theorems/7fa67354-da41-506d-8e7d-a8b1214b9956
-- title:
--   A product of positive integers is positive
-- statement:
--   If every element of a finite set `S ⊆ ℕ` is positive, then `∏_{t ∈ S} t > 0`.
--
--   _Role:_ a basic lemma in the reductions for Erdős Problem 307 (erdosproblems.com/307). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem307/Erdos307/Basic.lean#L56-L57

import Mathlib
import Definitions.hex_24.hex_2e.Def_E307_Basic

open Erdos307
open Finset

theorem Erdos307.prod_pos_of {S : Finset ℕ} (hS : ∀ s ∈ S, 0 < s) : 0 < ∏ t ∈ S, t := by sorry

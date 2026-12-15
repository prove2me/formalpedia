-- Prove2me | Theorems.hex_b8.hex_30.Thm_Erdos488_averaging
-- name    : Erdos488.averaging
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:39:01.181217+00:00
-- url     : https://prove2.me/theorems/b830f52c-489d-5cd7-b452-e9b5b008d287
-- title:
--   Averaging inequality, assuming the key inequality fails for every T ≥ 1
-- statement:
--   Averaging inequality, assuming the key inequality fails for every `T ≥ 1`.
--
--   _Role:_ part of a proof that Erdős Problem 488 (erdosproblems.com/488) has a negative answer, via a counterexample built from 61-smooth numbers; `Statement` is the formal-conjectures statement `erdos_488`. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem488/Erdos488/Analytic.lean#L89-L176

import Mathlib
import Definitions.hex_0a.hex_2e.Def_E488_Analytic

open Finset Real
open scoped Classical
open Erdos488

theorem Erdos488.averaging (H : ∀ T Z : ℕ, 1 ≤ T → W * (67 * T - 1) * F T Z < 2 * #(Aset T))
    (Y : ℕ) :
    W * (67 - 1 / 66000) * (99 / 100) * #{u ∈ Ioc 6600000 Y | u ∈ S} ≤
      2 * 4.25 * #{u ∈ Ioc 66000 (67 * Y) | u ∈ S} := by sorry

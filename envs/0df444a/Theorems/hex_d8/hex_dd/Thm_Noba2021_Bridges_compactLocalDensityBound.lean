-- Prove2me | Theorems.hex_d8.hex_dd.Thm_Noba2021_Bridges_compactLocalDensityBound
-- name    : Noba2021.Bridges.compactLocalDensityBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:19:50.201536+00:00
-- url     : https://prove2.me/theorems/d8ddc2c5-c63d-5d6b-ba1c-dda9ea7558b8
-- title:
--   Local density bounds are uniform on compact interior sets
-- statement:
--   Take a finite subcover by neighborhoods with density bounds.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory Set Noba2021
open scoped BigOperators
set_option autoImplicit false

theorem Noba2021.Bridges.compactLocalDensityBound (d : ℝ → ℝ) (S K : Set ℝ)
    (hK : IsCompact K) (hsub : K ⊆ S) (hd : LocBound d S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, |d x| ≤ C := by sorry
